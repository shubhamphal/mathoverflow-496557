module

public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Compactification.StoneCech
import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section

/-!
# Continuous Decidability of Second-Order Sentences in Ultraproducts

We resolve both open questions posed by Noah Schweber (MathOverflow #496557, June 2025) on the
topological complexity of second-order truth sets in countable ultraproducts over the Stone-Cech
compactification `Ultrafilter ℕ` and its nonprincipal remainder `NonprincipalUltrafilter`:

1. For every `n : ℕ` (and in fact uniformly in every first-order language `L`), there exists a
   single sequence of nonempty `L`-structures `B : ℕ → Type` such that every sentence in the
   Boolean closure of generalized `Σ^1_n` (including all strict prenex `Σ^1_n` and `Π^1_n`
   sentences with arbitrary relation arities and interleaved first-order quantifiers) is L-clopen
   on both `Ultrafilter ℕ` and `NonprincipalUltrafilter`, while a strict prenex positive-arity
   pure-equality `Σ^1_{n+1}` sentence has closed non-open (hence non-clopen) truth set on both
   spaces and a strict prenex positive-arity `Π^1_{n+1}` sentence has open non-closed truth set on
   both spaces.
2. For every `n : ℕ` and every language `L`, an unpartitioned sequence `A : ℕ → Type` separates
   `Σ^1_n` from `Σ^1_{n+1}` on `Ultrafilter ℕ` while rendering every full second-order sentence
   L-clopen on `NonprincipalUltrafilter`.
3. On `Ultrafilter ℕ`, factor cardinalities exhibit a sharp phase transition across all languages:
   finite factors suffice at `n = 0` and collapse completely at `n = 1`; countably infinite factors
   suffice at `n = 1` and collapse completely at `n = 2` (equivalently to eventual uniform finite
   size bounds and full second-order Los transfer), so every `n ≥ 2` requires infinitely many
   uncountable factors. On `NonprincipalUltrafilter`, pure-set sequences with factor sizes in
   `{< ℵ₀, ℵ₀, 2^{ℵ₀}}` already collapse at `n = 1`.
-/

namespace Mathoverflow496557

universe u v w w'

/-! ## Section 1: Full Finitary Second-Order Logic and the `Σ^1_n` Hierarchy -/

/-- Formulas of full finitary second-order logic over a first-order language `L`, indexed by the
list `ctx` of arities of free second-order relation variables and the count `m` of free first-order
variables. -/
inductive SOFormula (L : FirstOrder.Language.{u, v}) : List ℕ → ℕ → Type (max u v)
  | falsum {ctx : List ℕ} {m : ℕ} : SOFormula L ctx m
  | equal {ctx : List ℕ} {m : ℕ} : L.Term (Fin m) → L.Term (Fin m) → SOFormula L ctx m
  | rel {ctx : List ℕ} {m k : ℕ} :
      L.Relations k → (Fin k → L.Term (Fin m)) → SOFormula L ctx m
  | relVar {ctx : List ℕ} {m : ℕ} (j : Fin ctx.length) :
      (Fin (ctx.get j) → L.Term (Fin m)) → SOFormula L ctx m
  | imp {ctx : List ℕ} {m : ℕ} : SOFormula L ctx m → SOFormula L ctx m → SOFormula L ctx m
  | allFO {ctx : List ℕ} {m : ℕ} : SOFormula L ctx (m + 1) → SOFormula L ctx m
  | allSO {ctx : List ℕ} {m : ℕ} (r : ℕ) : SOFormula L (r :: ctx) m → SOFormula L ctx m
  | exSO {ctx : List ℕ} {m : ℕ} (r : ℕ) : SOFormula L (r :: ctx) m → SOFormula L ctx m

/-- Closed second-order sentences over `L`. -/
abbrev SOSentence (L : FirstOrder.Language.{u, v}) : Type (max u v) :=
  SOFormula L [] 0

/-- Negation of a second-order formula. -/
def SOFormula.neg {L : FirstOrder.Language.{u, v}} {ctx : List ℕ} {m : ℕ}
    (φ : SOFormula L ctx m) : SOFormula L ctx m :=
  φ.imp .falsum

/-- Conjunction of two second-order formulas. -/
def SOFormula.conj {L : FirstOrder.Language.{u, v}} {ctx : List ℕ} {m : ℕ}
    (φ ψ : SOFormula L ctx m) : SOFormula L ctx m :=
  (φ.imp ψ.neg).neg

/-- Disjunction of two second-order formulas. -/
def SOFormula.disj {L : FirstOrder.Language.{u, v}} {ctx : List ℕ} {m : ℕ}
    (φ ψ : SOFormula L ctx m) : SOFormula L ctx m :=
  φ.neg.imp ψ

/-- Existential first-order quantification. -/
def SOFormula.exFO {L : FirstOrder.Language.{u, v}} {ctx : List ℕ} {m : ℕ}
    (φ : SOFormula L ctx (m + 1)) : SOFormula L ctx m :=
  φ.neg.allFO.neg

/-- Standard full second-order relation environment assigning to each arity `r` in `ctx` an
arbitrary subset of `Fin r → M`. -/
def RelEnv (M : Type w) : List ℕ → Type w
  | [] => PUnit
  | r :: ctx => Set (Fin r → M) × RelEnv M ctx

/-- Lookup of the `j`-th relation in a `RelEnv`. -/
def RelEnv.get {M : Type w} :
    {ctx : List ℕ} → RelEnv M ctx → (j : Fin ctx.length) → Set (Fin (ctx.get j) → M)
  | _ :: _, (S, _), ⟨0, _⟩ => S
  | _ :: _, (_, env), ⟨j + 1, h⟩ => env.get ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Standard (full) Tarski satisfaction of a second-order formula in an `L`-structure `M`. -/
def SOFormula.Realize {L : FirstOrder.Language.{u, v}} (M : Type w) [L.Structure M] :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → RelEnv M ctx → (Fin m → M) → Prop
  | _, _, .falsum, _, _ => False
  | _, _, .equal t₁ t₂, _, v => t₁.realize v = t₂.realize v
  | _, _, .rel R ts, _, v =>
      FirstOrder.Language.Structure.RelMap R (fun i => (ts i).realize v)
  | _, _, .relVar j ts, env, v => (fun i => (ts i).realize v) ∈ env.get j
  | _, _, .imp φ ψ, env, v => φ.Realize M env v → ψ.Realize M env v
  | _, _, .allFO φ, env, v => ∀ x : M, φ.Realize M env (Fin.cons x v)
  | _, _, .allSO _ φ, env, v => ∀ S : Set (Fin _ → M), φ.Realize M (S, env) v
  | _, _, .exSO _ φ, env, v => ∃ S : Set (Fin _ → M), φ.Realize M (S, env) v

private abbrev empEnv (M : Type w) : RelEnv M [] := PUnit.unit

def SOSentence.Realize {L : FirstOrder.Language.{u, v}} (M : Type w) [L.Structure M]
    (φ : SOSentence L) : Prop :=
  SOFormula.Realize M φ ⟨⟩ Fin.elim0

/-- A second-order formula is first-order if it contains no second-order quantifiers. -/
def SOFormula.IsFirstOrder {L : FirstOrder.Language.{u, v}} :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | _, _, .falsum => True
  | _, _, .equal _ _ => True
  | _, _, .rel _ _ => True
  | _, _, .relVar _ _ => True
  | _, _, .imp φ ψ => φ.IsFirstOrder ∧ ψ.IsFirstOrder
  | _, _, .allFO φ => φ.IsFirstOrder
  | _, _, .allSO _ _ => False
  | _, _, .exSO _ _ => False

/-- Closure of a formula class under zero or more leading existential second-order quantifiers. -/
inductive IsExSOBlock {L : FirstOrder.Language.{u, v}}
    (P : {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop) :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | base {ctx : List ℕ} {m : ℕ} {φ : SOFormula L ctx m} : P φ → IsExSOBlock P φ
  | exSO {ctx : List ℕ} {m : ℕ} (r : ℕ) {φ : SOFormula L (r :: ctx) m} :
      IsExSOBlock P φ → IsExSOBlock P (.exSO r φ)

/-- Closure of a formula class under zero or more leading universal second-order quantifiers. -/
inductive IsAllSOBlock {L : FirstOrder.Language.{u, v}}
    (P : {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop) :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | base {ctx : List ℕ} {m : ℕ} {φ : SOFormula L ctx m} : P φ → IsAllSOBlock P φ
  | allSO {ctx : List ℕ} {m : ℕ} (r : ℕ) {φ : SOFormula L (r :: ctx) m} :
      IsAllSOBlock P φ → IsAllSOBlock P (.allSO r φ)

mutual

/-- Strict prenex `Σ^1_n` second-order formulas: `Σ^1_0` is first-order, and `Σ^1_{n+1}` consists
of zero or more existential relation quantifiers over `Π^1_n`. -/
def SOFormula.IsSigma1 {L : FirstOrder.Language.{u, v}} :
    ℕ → {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | 0, _, _, φ => φ.IsFirstOrder
  | n + 1, _, _, φ => IsExSOBlock (SOFormula.IsPi1 n) φ

/-- Strict prenex `Π^1_n` second-order formulas: `Π^1_0` is first-order, and `Π^1_{n+1}` consists
of zero or more universal relation quantifiers over `Σ^1_n`. -/
def SOFormula.IsPi1 {L : FirstOrder.Language.{u, v}} :
    ℕ → {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | 0, _, _, φ => φ.IsFirstOrder
  | n + 1, _, _, φ => IsAllSOBlock (SOFormula.IsSigma1 n) φ

end

/-- Simultaneous positive/first-order/polarity-respecting closure step generating generalized
`Σ^1_{n+1}` (`b = true`) and `Π^1_{n+1}` (`b = false`) formulas from the preceding level. -/
inductive IsGenStep {L : FirstOrder.Language.{u, v}}
    (prev : Bool → {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop) :
    Bool → {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | base {b : Bool} {ctx : List ℕ} {m : ℕ} {φ : SOFormula L ctx m} :
      prev (!b) φ → IsGenStep prev b φ
  | falsum {b : Bool} {ctx : List ℕ} {m : ℕ} : IsGenStep prev b (.falsum : SOFormula L ctx m)
  | imp {b : Bool} {ctx : List ℕ} {m : ℕ} {φ ψ : SOFormula L ctx m} :
      IsGenStep prev (!b) φ → IsGenStep prev b ψ → IsGenStep prev b (.imp φ ψ)
  | allFO {b : Bool} {ctx : List ℕ} {m : ℕ} {φ : SOFormula L ctx (m + 1)} :
      IsGenStep prev b φ → IsGenStep prev b (.allFO φ)
  | exSO {ctx : List ℕ} {m : ℕ} (r : ℕ) {φ : SOFormula L (r :: ctx) m} :
      IsGenStep prev true φ → IsGenStep prev true (.exSO r φ)
  | allSO {ctx : List ℕ} {m : ℕ} (r : ℕ) {φ : SOFormula L (r :: ctx) m} :
      IsGenStep prev false φ → IsGenStep prev false (.allSO r φ)

/-- Generalized `Σ^1_n` (`b = true`) and `Π^1_n` (`b = false`) hierarchy allowing interleaved
first-order quantification and polarity-respecting propositional combinations. -/
def SOFormula.IsGenHierarchy {L : FirstOrder.Language.{u, v}} :
    ℕ → Bool → {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | 0, _, _, _, φ => φ.IsFirstOrder
  | n + 1, b, _, _, φ => IsGenStep (SOFormula.IsGenHierarchy n) b φ

/-- Generalized `Σ^1_n` second-order formulas. -/
def SOFormula.IsGenSigma1 {L : FirstOrder.Language.{u, v}} (n : ℕ)
    {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx m) : Prop :=
  φ.IsGenHierarchy n true

/-- Boolean closure of generalized `Σ^1_n` (and hence also generalized `Π^1_n`) sentences. -/
inductive IsBoolGenSigma1 {L : FirstOrder.Language.{u, v}} (n : ℕ) :
    SOSentence L → Prop
  | of_gen {φ : SOSentence L} : φ.IsGenSigma1 n → IsBoolGenSigma1 n φ
  | falsum : IsBoolGenSigma1 n .falsum
  | imp {φ ψ : SOSentence L} :
      IsBoolGenSigma1 n φ → IsBoolGenSigma1 n ψ → IsBoolGenSigma1 n (.imp φ ψ)

/-- Predicate asserting that all quantified second-order relation variables have positive arity. -/
def SOFormula.HasPosArities {L : FirstOrder.Language.{u, v}} :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | _, _, .falsum => True
  | _, _, .equal _ _ => True
  | _, _, .rel _ _ => True
  | _, _, .relVar _ _ => True
  | _, _, .imp φ ψ => φ.HasPosArities ∧ ψ.HasPosArities
  | _, _, .allFO φ => φ.HasPosArities
  | _, _, .allSO r φ => 0 < r ∧ φ.HasPosArities
  | _, _, .exSO r φ => 0 < r ∧ φ.HasPosArities

/-- Predicate asserting that a formula uses no non-logical function or relation symbols of `L`. -/
def SOFormula.IsPureEquality {L : FirstOrder.Language.{u, v}} :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | _, _, .falsum => True
  | _, _, .equal (.var _) (.var _) => True
  | _, _, .equal _ _ => False
  | _, _, .rel _ _ => False
  | _, _, .relVar _ ts => ∀ i, ∃ x, ts i = .var x
  | _, _, .imp φ ψ => φ.IsPureEquality ∧ ψ.IsPureEquality
  | _, _, .allFO φ => φ.IsPureEquality
  | _, _, .allSO _ φ => φ.IsPureEquality
  | _, _, .exSO _ φ => φ.IsPureEquality

/-! ## Section 2: Stone-Cech Ultraproduct Truth Sets and L-Clopenness -/

/-- The truth set in `βℕ = Ultrafilter ℕ` of a second-order sentence `φ` with respect to a
countable sequence of `L`-structures `A`. -/
def UltraproductTruthSet {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] (φ : SOSentence L) : Set (Ultrafilter ℕ) :=
  {u : Ultrafilter ℕ | φ.Realize ((u : Filter ℕ).Product A)}

/-- A second-order sentence `φ` is L-clopen with respect to `A` if its ultraproduct truth set is
clopen in the Stone-Cech topology on `Ultrafilter ℕ`. -/
def IsLClopen {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] (φ : SOSentence L) : Prop :=
  IsClopen (UltraproductTruthSet A φ)

/-- The Stone-Cech remainder `βℕ \ ℕ` of nonprincipal ultrafilters on `ℕ`, carrying the subspace
topology induced from `Ultrafilter ℕ`. -/
abbrev NonprincipalUltrafilter : Type :=
  {u : Ultrafilter ℕ // ∀ i : ℕ, u ≠ pure i}

/-- The truth set in `βℕ \ ℕ` of `φ` with respect to `A`. -/
def NonprincipalTruthSet {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] (φ : SOSentence L) : Set NonprincipalUltrafilter :=
  {u : NonprincipalUltrafilter | φ.Realize ((u.1 : Filter ℕ).Product A)}

/-- A second-order sentence `φ` is L-clopen on `βℕ \ ℕ` with respect to `A` if its nonprincipal
ultraproduct truth set is clopen in the subspace topology on `NonprincipalUltrafilter`. -/
def IsLClopenNonprincipal {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] (φ : SOSentence L) : Prop :=
  IsClopen (NonprincipalTruthSet A φ)

/-- The first-order language with a single binary relation symbol (used for linear orders). -/
def BinaryRelLanguage : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 2 => PUnit
    | _ => PEmpty

/-! ## Section 3: Basic Hierarchy, Isomorphism Invariance, and Stone-Cech Lemmas -/
private theorem conj_realize {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {ctx : List ℕ} {m : ℕ} (φ ψ : SOFormula L ctx m) (env : RelEnv M ctx) (v : Fin m → M) :
    (φ.conj ψ).Realize M env v ↔ φ.Realize M env v ∧ ψ.Realize M env v := by
  simp only [SOFormula.conj, SOFormula.neg, SOFormula.Realize]
  exact ⟨fun h => Classical.byContradiction fun h' => h fun hp hq => h' ⟨hp, hq⟩,
    fun ⟨hp, hq⟩ h => h hp hq⟩

private theorem disj_realize {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {ctx : List ℕ} {m : ℕ} (φ ψ : SOFormula L ctx m) (env : RelEnv M ctx) (v : Fin m → M) :
    (φ.disj ψ).Realize M env v ↔ φ.Realize M env v ∨ ψ.Realize M env v := by
  simp only [SOFormula.disj, SOFormula.neg, SOFormula.Realize]
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr h,
    fun h hnp => h.elim (fun hp => False.elim (hnp hp)) id⟩

private theorem exFO_realize {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]
    {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx (m + 1)) (env : RelEnv M ctx) (v : Fin m → M) :
    φ.exFO.Realize M env v ↔ ∃ x : M, φ.Realize M env (Fin.cons x v) := by
  simp only [SOFormula.exFO, SOFormula.neg, SOFormula.Realize]
  exact ⟨fun h => Classical.byContradiction fun h' => h fun x hx => h' ⟨x, hx⟩,
    fun ⟨x, hx⟩ h => h x hx⟩

private theorem isSigma1_to_gen :
    ∀ (n : ℕ) {L : FirstOrder.Language.{u, v}} {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx m),
      (φ.IsSigma1 n → φ.IsGenHierarchy n true) ∧ (φ.IsPi1 n → φ.IsGenHierarchy n false)
  | 0, _, _, _, _ => ⟨id, id⟩
  | n + 1, _, _, _, _ =>
    ⟨fun h => by
        induction h with
        | base hp => exact .base ((isSigma1_to_gen n _).2 hp)
        | exSO r _ ih => exact .exSO r ih,
      fun h => by
        induction h with
        | base hs => exact .base ((isSigma1_to_gen n _).1 hs)
        | allSO r _ ih => exact .allSO r ih⟩

private theorem isSigma1_imp_boolGen {L : FirstOrder.Language.{u, v}} {n : ℕ}
    {φ : SOSentence L} (h : φ.IsSigma1 n) : IsBoolGenSigma1 n φ :=
  .of_gen ((isSigma1_to_gen n φ).1 h)

private def mapRelEnv {M : Type w} {N : Type w'} (e : M ≃ N) :
    {ctx : List ℕ} → RelEnv M ctx → RelEnv N ctx
  | [], _ => ⟨⟩
  | _ :: _, (S, env) => ({f | (fun i => e.symm (f i)) ∈ S}, mapRelEnv e env)

private theorem mapRelEnv_get {M : Type w} {N : Type w'} (e : M ≃ N) :
    ∀ {ctx : List ℕ} (env : RelEnv M ctx) (j : Fin ctx.length) (f : Fin (ctx.get j) → M),
      (fun i => e (f i)) ∈ (mapRelEnv e env).get j ↔ f ∈ env.get j
  | _ :: _, (S, _), ⟨0, _⟩, f => by
    change (fun i => e.symm (e (f i))) ∈ S ↔ f ∈ S
    simp only [Equiv.symm_apply_apply]
  | _ :: _, (_, env), ⟨j + 1, h⟩, f =>
    mapRelEnv_get e env ⟨j, Nat.lt_of_succ_lt_succ h⟩ f

private theorem term_realize_equiv {L : FirstOrder.Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N] (e : L.Equiv M N) {m : ℕ} (v : Fin m → M) :
    ∀ t : L.Term (Fin m), t.realize (e ∘ v) = e (t.realize v)
  | .var _ => rfl
  | .func f ts => by
    simp only [FirstOrder.Language.Term.realize, e.map_fun]
    congr 1
    funext i
    exact term_realize_equiv e v (ts i)

private theorem realize_equiv {L : FirstOrder.Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N] (e : L.Equiv M N) :
    ∀ {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx m) (env : RelEnv M ctx) (v : Fin m → M),
      φ.Realize N (mapRelEnv e.toEquiv env) (e ∘ v) ↔ φ.Realize M env v
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .equal t₁ t₂, _, v => by
    simp only [SOFormula.Realize, term_realize_equiv e v, e.injective.eq_iff]
  | _, _, .rel R ts, _, v => by
    simp only [SOFormula.Realize, term_realize_equiv e v]
    exact e.map_rel R (fun i => (ts i).realize v)
  | _, _, .relVar j ts, env, v => by
    simp only [SOFormula.Realize, term_realize_equiv e v]
    exact mapRelEnv_get e.toEquiv env j (fun i => (ts i).realize v)
  | _, _, .imp φ ψ, env, v =>
    imp_congr (realize_equiv e φ env v) (realize_equiv e ψ env v)
  | _, _, .allFO φ, env, v => by
    simp only [SOFormula.Realize]
    refine ⟨fun h x => ?_, fun h y => ?_⟩
    · have h' := h (e x)
      have hfc : Fin.cons (e x) (e ∘ v) = e ∘ Fin.cons x v := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      rw [hfc] at h'
      exact (realize_equiv e φ env (Fin.cons x v)).1 h'
    · have h' := (realize_equiv e φ env (Fin.cons (e.symm y) v)).2 (h (e.symm y))
      have hfc : e ∘ Fin.cons (e.symm y) v = Fin.cons y (e ∘ v) := by
        funext i; refine Fin.cases (e.apply_symm_apply y) (fun _ => rfl) i
      rwa [hfc] at h'
  | _, _, .allSO r φ, env, v => by
    simp only [SOFormula.Realize]
    refine ⟨fun h S => (realize_equiv e φ (S, env) v).1 (h _), fun h T => ?_⟩
    let S : Set (Fin r → M) := {f | (fun i => e (f i)) ∈ T}
    have hST : ({g : Fin r → N | (fun i => e.symm (g i)) ∈ S} : Set (Fin r → N)) = T :=
      Set.ext fun g => by
        change (fun i => e (e.symm (g i))) ∈ T ↔ g ∈ T
        simp only [e.apply_symm_apply]
    have h' := (realize_equiv e φ (S, env) v).2 (h S)
    change φ.Realize N ({g : Fin r → N | (fun i => e.symm (g i)) ∈ S}, mapRelEnv e.toEquiv env)
      (e ∘ v) at h'
    rwa [hST] at h'
  | _, _, .exSO r φ, env, v => by
    simp only [SOFormula.Realize]
    refine ⟨fun ⟨T, hT⟩ => ?_, fun ⟨S, hS⟩ => ⟨_, (realize_equiv e φ (S, env) v).2 hS⟩⟩
    let S : Set (Fin r → M) := {f | (fun i => e (f i)) ∈ T}
    have hST : ({g : Fin r → N | (fun i => e.symm (g i)) ∈ S} : Set (Fin r → N)) = T :=
      Set.ext fun g => by
        change (fun i => e (e.symm (g i))) ∈ T ↔ g ∈ T
        simp only [e.apply_symm_apply]
    refine ⟨S, (realize_equiv e φ (S, env) v).1 ?_⟩
    change φ.Realize N ({g : Fin r → N | (fun i => e.symm (g i)) ∈ S}, mapRelEnv e.toEquiv env)
      (e ∘ v)
    rwa [hST]

private theorem sent_realize_eqv {L : FirstOrder.Language.{u, v}} {M N : Type w}
    [L.Structure M] [L.Structure N] (e : L.Equiv M N) (φ : SOSentence L) :
    φ.Realize N ↔ φ.Realize M := by
  have h := realize_equiv e φ ⟨⟩ Fin.elim0
  have hv : (e ∘ (Fin.elim0 : Fin 0 → M)) = Fin.elim0 := funext fun i => Fin.elim0 i
  simpa only [SOSentence.Realize, mapRelEnv, hv] using h

private noncomputable def upPureEqv {L : FirstOrder.Language.{u, v}}
    (A : ℕ → Type w) [∀ j, L.Structure (A j)] [∀ j, Nonempty (A j)] (i : ℕ) :
    L.Equiv (((pure i : Ultrafilter ℕ) : Filter ℕ).Product A) (A i) where
  toFun := Quotient.lift (s := ((pure i : Ultrafilter ℕ) : Filter ℕ).productSetoid A)
    (fun f => f i) (fun a b h => Filter.mem_pure.1 (show {j | a j =
      b j} ∈ (pure i : Filter ℕ) from h))
  invFun x := Quotient.mk (((pure i : Ultrafilter ℕ) : Filter ℕ).productSetoid A)
    (fun j => if h : j = i then h ▸ x else Classical.arbitrary (A j))
  left_inv q := Quotient.inductionOn q fun f => Quotient.sound (Filter.mem_pure.2 (dif_pos rfl))
  right_inv x := by change (if h : i = i then h ▸ x else _) = x; exact dif_pos rfl
  map_fun' f xs := by
    have hq : ∀ k, ∃ g : ∀ j, A j,
        xs k = (g : ((pure i : Ultrafilter ℕ) : Filter ℕ).Product A) :=
      fun k => Quotient.inductionOn (xs k) fun g => ⟨g, rfl⟩
    choose g hg using hq
    have hxs : xs = fun k =>
        (g k : ((pure i : Ultrafilter ℕ) : Filter ℕ).Product A) := funext hg
    have hfc := FirstOrder.Language.Ultraproduct.funMap_cast
      (u := (pure i : Ultrafilter ℕ)) (M := A) f g
    rw [hxs]
    exact congrArg (Quotient.lift (fun a : ∀ j, A j => a i) _) hfc
  map_rel' R xs := by
    have hq : ∀ k, ∃ g : ∀ j, A j,
        xs k = (g : ((pure i : Ultrafilter ℕ) : Filter ℕ).Product A) :=
      fun k => Quotient.inductionOn (xs k) fun g => ⟨g, rfl⟩
    choose g hg using hq
    have hxs : xs = fun k =>
        (g k : ((pure i : Ultrafilter ℕ) : Filter ℕ).Product A) := funext hg
    rw [hxs]
    exact ((FirstOrder.Language.Ultraproduct.realize_formula_cast
      (u := (pure i : Ultrafilter ℕ)) (M := A)
      (FirstOrder.Language.Relations.formula R FirstOrder.Language.Term.var) g).trans
      Filter.eventually_pure).symm

private theorem basic_isClopen (s : Set ℕ) : IsClopen {u : Ultrafilter ℕ | s ∈ u} :=
  ⟨ultrafilter_isClosed_basic s, ultrafilter_isOpen_basic s⟩

private theorem basic_nonprincipal_isClopen (s : Set ℕ) :
    IsClopen {u : NonprincipalUltrafilter | s ∈ u.1} :=
  (basic_isClopen s).preimage continuous_subtype_val

private theorem isLClopen_imp_nonprincipal {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] {φ : SOSentence L} (h : IsLClopen A φ) :
    IsLClopenNonprincipal A φ :=
  h.preimage continuous_subtype_val

private theorem isLClopen_of_const {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] {φ : SOSentence L} {P : Prop}
    (h : ∀ u : Ultrafilter ℕ, φ.Realize ((u : Filter ℕ).Product A) ↔ P) :
    IsLClopen A φ := by
  by_cases hP : P
  · have heq : UltraproductTruthSet A φ = Set.univ :=
      Set.ext fun u => ⟨fun _ => trivial, fun _ => (h u).2 hP⟩
    rw [IsLClopen, heq]
    exact isClopen_univ
  · have heq : UltraproductTruthSet A φ = ∅ :=
      Set.ext fun u => ⟨fun hu => hP ((h u).1 hu), False.elim⟩
    rw [IsLClopen, heq]
    exact isClopen_empty

private theorem isLClopenNonprincipal_of_const {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] {φ : SOSentence L} {P : Prop}
    (h : ∀ u : NonprincipalUltrafilter, φ.Realize ((u.1 : Filter ℕ).Product A) ↔ P) :
    IsLClopenNonprincipal A φ := by
  by_cases hP : P
  · have heq : NonprincipalTruthSet A φ = Set.univ :=
      Set.ext fun u => ⟨fun _ => trivial, fun _ => (h u).2 hP⟩
    rw [IsLClopenNonprincipal, heq]
    exact isClopen_univ
  · have heq : NonprincipalTruthSet A φ = ∅ :=
      Set.ext fun u => ⟨fun hu => hP ((h u).1 hu), False.elim⟩
    rw [IsLClopenNonprincipal, heq]
    exact isClopen_empty

private theorem isLClopen_boolClosure {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] {n : ℕ}
    (hgen : ∀ φ : SOSentence L, φ.IsGenSigma1 n → IsLClopen A φ) :
    ∀ {φ : SOSentence L}, IsBoolGenSigma1 n φ → IsLClopen A φ
  | _, .of_gen h => hgen _ h
  | _, .falsum => by
    have heq : UltraproductTruthSet A (.falsum : SOSentence L) = ∅ :=
      Set.ext fun _ => ⟨False.elim, False.elim⟩
    rw [IsLClopen, heq]
    exact isClopen_empty
  | _, @IsBoolGenSigma1.imp _ _ φ ψ h₁ h₂ => by
    have heq : UltraproductTruthSet A (.imp φ ψ) =
        (UltraproductTruthSet A φ)ᶜ ∪ UltraproductTruthSet A ψ :=
      Set.ext fun _ => imp_iff_not_or
    rw [IsLClopen, heq]
    exact (isLClopen_boolClosure A hgen h₁).compl.union (isLClopen_boolClosure A hgen h₂)

private theorem ultrafilter_eq_pure_of_singleton {u : Ultrafilter ℕ} {i : ℕ}
    (hi : ({i} : Set ℕ) ∈ u) : u = pure i := by
  ext s
  refine ⟨fun hs => ?_, fun (his : i ∈ s) =>
    Filter.mem_of_superset hi (Set.singleton_subset_iff.2 his)⟩
  obtain ⟨j, hjs, hji⟩ := Filter.nonempty_of_mem (Filter.inter_mem hs hi)
  have hji' : j = i := hji
  exact hji' ▸ hjs

private theorem ultrafilter_nonp_iff (u : Ultrafilter ℕ) :
    (∀ i : ℕ, u ≠ pure i) ↔ (u : Filter ℕ) ≤ Filter.cofinite := by
  refine ⟨fun h s hs => ?_, fun h i hi => ?_⟩
  · by_contra hns
    have hsc : sᶜ ∈ u := (u.mem_or_compl_mem s).resolve_left hns
    have hfin : sᶜ.Finite := hs
    obtain ⟨i, _, hi⟩ : ∃ i ∈ sᶜ, ({i} : Set ℕ) ∈ u := by
      refine hfin.induction_on (s := sᶜ)
        (fun h0 => False.elim (u.neBot.1 (Filter.empty_mem_iff_bot.1 h0)))
        (fun {a t} _ _ ih hat => ?_) hsc
      rcases u.union_mem_iff.1 (by simpa only [Set.insert_eq] using hat) with ha | ht
      · exact ⟨a, Set.mem_insert a t, ha⟩
      · obtain ⟨i, hit, hi⟩ := ih ht
        exact ⟨i, Set.mem_insert_of_mem a hit, hi⟩
    exact h i (ultrafilter_eq_pure_of_singleton hi)
  · subst hi
    have hmem : ({i}ᶜ : Set ℕ) ∈ (pure i : Filter ℕ) :=
      h (Filter.mem_cofinite.2 (by simpa only [compl_compl] using Set.finite_singleton i))
    exact hmem rfl

private theorem exists_nonp_of_inf {s : Set ℕ} (hs : s.Infinite) :
    ∃ u : NonprincipalUltrafilter, s ∈ u.1 := by
  have hnb : (Filter.cofinite ⊓ Filter.principal s).NeBot :=
    Filter.cofinite_inf_principal_neBot_iff.2 hs
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (Filter.cofinite ⊓ Filter.principal s)
  have hcof : (u : Filter ℕ) ≤ Filter.cofinite := hu.trans inf_le_left
  have hmem : s ∈ u := Filter.le_principal_iff.1 (hu.trans inf_le_right)
  exact ⟨⟨u, (ultrafilter_nonp_iff u).2 hcof⟩, hmem⟩

private theorem ultrafilter_biUnion_mem_iff {α : Type*} (u : Ultrafilter ℕ) {I : Set α}
    (hI : I.Finite) (f : α → Set ℕ) :
    (⋃ a ∈ I, f a) ∈ u ↔ ∃ a ∈ I, f a ∈ u := by
  refine ⟨?_, fun ⟨a, ha, hfa⟩ => Filter.mem_of_superset hfa (Set.subset_biUnion_of_mem ha)⟩
  refine hI.induction_on (s := I)
    (fun h0 => by
      have hem : (∅ : Set ℕ) ∈ u := by simpa only [Set.biUnion_empty] using h0
      exact False.elim (u.neBot.1 (Filter.empty_mem_iff_bot.1 hem)))
    fun {a t} _ _ ih hmem => ?_
  have hun : f a ∪ (⋃ b ∈ t, f b) ∈ u := by simpa only [Set.biUnion_insert] using hmem
  rcases u.union_mem_iff.1 hun with hfa | hft
  · exact ⟨a, Set.mem_insert a t, hfa⟩
  · obtain ⟨b, hbt, hfb⟩ := ih hft
    exact ⟨b, Set.mem_insert_of_mem a hbt, hfb⟩

private theorem ultrafilter_isClopen_iff (W : Set (Ultrafilter ℕ)) :
    IsClopen W ↔ ∃ s : Set ℕ, W = {u : Ultrafilter ℕ | s ∈ u} := by
  refine ⟨fun hW => ?_, fun ⟨s, hs⟩ => hs ▸ basic_isClopen s⟩
  have hcov : ∀ u : W, ∃ s : Set ℕ, s ∈ u.1 ∧ {v : Ultrafilter ℕ | s ∈ v} ⊆ W := fun u => by
    obtain ⟨B, ⟨s, rfl⟩, hus, hBW⟩ :=
      (TopologicalSpace.IsTopologicalBasis.isOpen_iff ultrafilterBasis_is_basis).1 hW.2 u.1 u.2
    exact ⟨s, hus, hBW⟩
  choose s hus hsW using hcov
  obtain ⟨F, hFcov⟩ := hW.1.isCompact.elim_finite_subcover
    (fun u : W => {v : Ultrafilter ℕ | s u ∈ v})
    (fun _ => ultrafilter_isOpen_basic _)
    (fun u hu => Set.mem_iUnion.2 ⟨⟨u, hu⟩, hus ⟨u, hu⟩⟩)
  refine ⟨⋃ u ∈ (F : Set W), s u, Set.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · obtain ⟨u, hvu⟩ := Set.mem_iUnion.1 (hFcov hv)
    obtain ⟨huF, hvsu⟩ := Set.mem_iUnion.1 hvu
    exact Filter.mem_of_superset hvsu (Set.subset_biUnion_of_mem huF)
  · obtain ⟨u, _, hvsu⟩ := (ultrafilter_biUnion_mem_iff v F.finite_toSet s).1 hv
    exact hsW u hvsu

private theorem nonprincipal_set_isClosed :
    IsClosed {u : Ultrafilter ℕ | ∀ i : ℕ, u ≠ pure i} := by
  have heq : {u : Ultrafilter ℕ | ∀ i : ℕ, u ≠ pure i} =
      ⋂ i : ℕ, {u : Ultrafilter ℕ | ({i}ᶜ : Set ℕ) ∈ u} :=
    Set.ext fun u =>
      ⟨fun h => Set.mem_iInter.2 fun i =>
          (u.mem_or_compl_mem ({i}ᶜ)).resolve_right fun hci =>
            h i (ultrafilter_eq_pure_of_singleton (by simpa only [compl_compl] using hci)),
        fun h i hi => by
          have hi' : ({i}ᶜ : Set ℕ) ∈ u := Set.mem_iInter.1 h i
          rw [hi] at hi'
          exact hi' rfl⟩
  rw [heq]
  exact isClosed_iInter fun _ => ultrafilter_isClosed_basic _

private theorem nonprincipal_set_not_isOpen :
    ¬ IsOpen {u : Ultrafilter ℕ | ∀ i : ℕ, u ≠ pure i} := by
  intro hop
  obtain ⟨u, _⟩ := exists_nonp_of_inf Set.infinite_univ
  obtain ⟨B, ⟨s, rfl⟩, hus, hB⟩ :=
    (TopologicalSpace.IsTopologicalBasis.isOpen_iff ultrafilterBasis_is_basis).1 hop u.1 u.2
  obtain ⟨i, his⟩ : s.Nonempty := Filter.nonempty_of_mem hus
  exact hB (show s ∈ (pure i : Ultrafilter ℕ) from his) i rfl

private theorem nonprincipal_set_not_isClopen :
    ¬ IsClopen {u : Ultrafilter ℕ | ∀ i : ℕ, u ≠ pure i} :=
  fun h => nonprincipal_set_not_isOpen h.2

private theorem nonprincipal_isClopen_iff (W : Set NonprincipalUltrafilter) :
    IsClopen W ↔ ∃ s : Set ℕ, W = {u : NonprincipalUltrafilter | s ∈ u.1} := by
  refine ⟨fun hW => ?_, fun ⟨s, hs⟩ => hs ▸ basic_nonprincipal_isClopen s⟩
  obtain ⟨U, hUopen, hUW⟩ := isOpen_induced_iff.1 hW.2
  obtain ⟨C, hCclosed, hCW⟩ := isClosed_induced_iff.1 hW.1
  have himg : Subtype.val '' W = {u : Ultrafilter ℕ | ∀ i : ℕ, u ≠ pure i} ∩ C := by
    ext v
    refine ⟨fun ⟨u, huW, huv⟩ => ⟨huv ▸ u.2, ?_⟩, fun ⟨hv, hvC⟩ => ⟨⟨v, hv⟩, ?_, rfl⟩⟩
    · have huC : u.1 ∈ C := by change u ∈ Subtype.val ⁻¹' C; rw [hCW]; exact huW
      exact huv ▸ huC
    · rw [← hCW]; exact hvC
  have hWcomp : IsCompact (Subtype.val '' W) := by
    rw [himg]
    exact (nonprincipal_set_isClosed.inter hCclosed).isCompact
  have hcov : ∀ u : W, ∃ s : Set ℕ, s ∈ u.1.1 ∧ {v : Ultrafilter ℕ | s ∈ v} ⊆ U := fun u => by
    have huU : u.1.1 ∈ U := by change u.1 ∈ Subtype.val ⁻¹' U; rw [hUW]; exact u.2
    obtain ⟨B, ⟨s, rfl⟩, hus, hBU⟩ :=
      (TopologicalSpace.IsTopologicalBasis.isOpen_iff ultrafilterBasis_is_basis).1 hUopen u.1.1 huU
    exact ⟨s, hus, hBU⟩
  choose s hus hsU using hcov
  obtain ⟨F, hFcov⟩ := hWcomp.elim_finite_subcover
    (fun u : W => {v : Ultrafilter ℕ | s u ∈ v})
    (fun _ => ultrafilter_isOpen_basic _)
    (fun v ⟨u, huW, huv⟩ => huv ▸ Set.mem_iUnion.2 ⟨⟨u, huW⟩, hus ⟨u, huW⟩⟩)
  refine ⟨⋃ u ∈ (F : Set W), s u, Set.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · obtain ⟨u, hvu⟩ := Set.mem_iUnion.1 (hFcov ⟨v, hv, rfl⟩)
    obtain ⟨huF, hvsu⟩ := Set.mem_iUnion.1 hvu
    exact Filter.mem_of_superset hvsu (Set.subset_biUnion_of_mem huF)
  · obtain ⟨u, _, hvsu⟩ := (ultrafilter_biUnion_mem_iff v.1 F.finite_toSet s).1 hv
    have hvU : v.1 ∈ U := hsU u hvsu
    rw [← hUW]
    exact hvU

private def cPair (a b : ℕ) : ℕ :=
  (a + b) * (a + b + 1) / 2 + a

private theorem tri_step (s : ℕ) : s * (s + 1) / 2 + (s + 1) = (s + 1) * (s + 2) / 2 := by
  have h : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
    calc (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
      _ = s * (s + 1) + 2 * (s + 1) := by rw [Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2]
  rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private theorem cPair_zero_succ (b : ℕ) : cPair 0 (b + 1) = cPair b 0 + 1 := by
  simp only [cPair, zero_add, add_zero]
  exact (tri_step b).symm

private theorem cPair_succ_left (a b : ℕ) : cPair (a + 1) b = cPair a (b + 1) + 1 := by
  simp only [cPair]
  have h1 : a + 1 + b = a + (b + 1) := by omega
  rw [h1]
  omega

private theorem tri_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    s₁ * (s₁ + 1) / 2 ≤ s₂ * (s₂ + 1) / 2 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [← tri_step m]
    exact le_trans ih (Nat.le_add_right _ _)

private theorem cPair_lt_of_sum_lt {a₁ b₁ a₂ b₂ : ℕ} (h : a₁ + b₁ < a₂ + b₂) :
    cPair a₁ b₁ < cPair a₂ b₂ := by
  have h1 : cPair a₁ b₁ < (a₁ + b₁ + 1) * (a₁ + b₁ + 2) / 2 := by
    rw [← tri_step (a₁ + b₁), cPair]
    exact Nat.add_lt_add_left (by omega : a₁ < a₁ + b₁ + 1) _
  have h2 : (a₁ + b₁ + 1) * (a₁ + b₁ + 2) / 2 ≤ cPair a₂ b₂ :=
    le_trans (tri_mono (Nat.succ_le_of_lt h)) (Nat.le_add_right _ _)
  exact lt_of_lt_of_le h1 h2

private theorem cPair_injective {a₁ b₁ a₂ b₂ : ℕ} (h : cPair a₁ b₁ = cPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    rcases lt_trichotomy (a₁ + b₁) (a₂ + b₂) with hlt | heq | hgt
    · exact False.elim ((cPair_lt_of_sum_lt hlt).ne h)
    · exact heq
    · exact False.elim ((cPair_lt_of_sum_lt hgt).ne h.symm)
  have ha : a₁ = a₂ := by
    simp only [cPair, hsum] at h
    exact Nat.add_left_cancel h
  exact ⟨ha, by omega⟩

private theorem cPair_surjective : ∀ n : ℕ, ∃ a b : ℕ, cPair a b = n
  | 0 => ⟨0, 0, rfl⟩
  | n + 1 => by
    obtain ⟨a, b, rfl⟩ := cPair_surjective n
    cases b with
    | zero => exact ⟨0, a + 1, cPair_zero_succ a⟩
    | succ b => exact ⟨a + 1, b, cPair_succ_left a b⟩

private theorem right_le_cPair (a b : ℕ) : b ≤ cPair a b := by
  cases b with
  | zero => exact Nat.zero_le _
  | succ b' =>
    have h1 : 2 ≤ a + (b' + 1) + 1 := by omega
    have h2 : (b' + 1) * 2 ≤ (a + (b' + 1)) * (a + (b' + 1) + 1) :=
      Nat.mul_le_mul (Nat.le_add_left _ a) h1
    have h3 : b' + 1 ≤ (a + (b' + 1)) * (a + (b' + 1) + 1) / 2 :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2)).2 h2
    exact le_trans h3 (Nat.le_add_right _ a)

private theorem right_lt_cPair_of_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : b < cPair a b := by
  have h : b ≤ (a + b) * (a + b + 1) / 2 := by
    cases b with
    | zero => exact Nat.zero_le _
    | succ b' =>
      refine (Nat.le_div_iff_mul_le (by omega : 0 < 2)).2 ?_
      exact Nat.mul_le_mul (Nat.le_add_left _ a) (by omega)
  exact lt_of_le_of_lt h (Nat.lt_add_of_pos_right ha)

private noncomputable def cFst (n : ℕ) : ℕ :=
  (cPair_surjective n).choose

private def cFiber (m : ℕ) : Set ℕ :=
  {i : ℕ | cFst i = m}

private theorem cFst_cPair (a b : ℕ) : cFst (cPair a b) = a := by
  have h := (cPair_surjective (cPair a b)).choose_spec
  exact (cPair_injective h.choose_spec).1

private theorem cFiber_infinite (m : ℕ) : (cFiber m).Infinite :=
  Set.infinite_of_injective_forall_mem
    (fun _ _ h => (cPair_injective h).2)
    (fun r => cFst_cPair m r)

private theorem cFiber_avoiding_isClosed :
    IsClosed {u : Ultrafilter ℕ | ∀ m : ℕ, cFiber m ∉ u} := by
  have heq : {u : Ultrafilter ℕ | ∀ m : ℕ, cFiber m ∉ u} =
      ⋂ m : ℕ, {u : Ultrafilter ℕ | (cFiber m)ᶜ ∈ u} :=
    Set.ext fun u =>
      ⟨fun h => Set.mem_iInter.2 fun m => Ultrafilter.compl_mem_iff_notMem.2 (h m),
        fun h m => Ultrafilter.compl_mem_iff_notMem.1 (Set.mem_iInter.1 h m)⟩
  rw [heq]
  exact isClosed_iInter fun _ => ultrafilter_isClosed_basic _

private theorem cFiber_avoiding_nonprincipal_isClosed :
    IsClosed {u : NonprincipalUltrafilter | ∀ m : ℕ, cFiber m ∉ u.1} :=
  cFiber_avoiding_isClosed.preimage continuous_subtype_val

private theorem cFiber_avoiding_nonprincipal_not_isClopen :
    ¬ IsClopen {u : NonprincipalUltrafilter | ∀ m : ℕ, cFiber m ∉ u.1} := by
  intro hcl
  obtain ⟨s, hs⟩ := (nonprincipal_isClopen_iff _).1 hcl
  have hmem : ∀ v : NonprincipalUltrafilter, (∀ m : ℕ, cFiber m ∉ v.1) ↔ s ∈ v.1 :=
    fun v => Set.ext_iff.1 hs v
  have hfin : ∀ m : ℕ, (s ∩ cFiber m).Finite := fun m => by
    by_contra hinf
    obtain ⟨v, hv⟩ := exists_nonp_of_inf hinf
    have hvs : s ∈ v.1 := Filter.mem_of_superset hv Set.inter_subset_left
    have hvm : cFiber m ∈ v.1 := Filter.mem_of_superset hv Set.inter_subset_right
    exact (hmem v).2 hvs m hvm
  have hpick : ∀ m : ℕ, ∃ a : ℕ, a ∈ cFiber m ∧ a ∉ s := fun m => by
    obtain ⟨a, ham, hans⟩ := ((cFiber_infinite m).sdiff (hfin m)).nonempty
    exact ⟨a, ham, fun has => hans ⟨has, ham⟩⟩
  choose a ham hans using hpick
  have hainj : Function.Injective a := fun m₁ m₂ heq => by
    have h₁ : cFst (a m₁) = m₁ := ham m₁
    have h₂ : cFst (a m₂) = m₂ := ham m₂
    rw [heq] at h₁
    exact h₁.symm.trans h₂
  have hAinf : (Set.range a).Infinite :=
    Set.infinite_of_injective_forall_mem hainj fun m => ⟨m, rfl⟩
  obtain ⟨v, hvA⟩ := exists_nonp_of_inf hAinf
  have hvavoid : ∀ m : ℕ, cFiber m ∉ v.1 := fun m hvm => by
    have hsub : Set.range a ∩ cFiber m ⊆ {a m} := by
      rintro _ ⟨⟨m', rfl⟩, hm'⟩
      have heq : m' = m := (ham m').symm.trans hm'
      subst heq
      exact rfl
    have hsing : ({a m} : Set ℕ) ∈ v.1 :=
      Filter.mem_of_superset (Filter.inter_mem hvA hvm) hsub
    exact v.2 (a m) (ultrafilter_eq_pure_of_singleton hsing)
  have hvs : s ∈ v.1 := (hmem v).1 hvavoid
  obtain ⟨_, ⟨m, rfl⟩, hxs⟩ := Filter.nonempty_of_mem (Filter.inter_mem hvA hvs)
  exact hans m hxs

private theorem cFiber_avoiding_nonprincipal_not_isOpen :
    ¬ IsOpen {u : NonprincipalUltrafilter | ∀ m : ℕ, cFiber m ∉ u.1} :=
  fun hop => cFiber_avoiding_nonprincipal_not_isClopen
    ⟨cFiber_avoiding_nonprincipal_isClosed, hop⟩

private theorem cFiber_avoiding_not_isOpen :
    ¬ IsOpen {u : Ultrafilter ℕ | ∀ m : ℕ, cFiber m ∉ u} :=
  fun hop => cFiber_avoiding_nonprincipal_not_isOpen (hop.preimage continuous_subtype_val)

private theorem cFiber_avoiding_not_isClopen :
    ¬ IsClopen {u : Ultrafilter ℕ | ∀ m : ℕ, cFiber m ∉ u} :=
  fun h => cFiber_avoiding_not_isOpen h.2

/-! ## Section 4: First-Order Los Theorem and Subsingleton Collapse -/
private theorem firstOrder_los_aux {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] [∀ i, Nonempty (A i)] (u : Ultrafilter ℕ) :
    ∀ {m : ℕ} (φ : SOFormula L [] m) (_ : φ.IsFirstOrder) (g : Fin m → ∀ i, A i),
      φ.Realize ((u : Filter ℕ).Product A) ⟨⟩
          (fun k => (g k : (u : Filter ℕ).Product A)) ↔
        {i : ℕ | φ.Realize (A i) ⟨⟩ (fun k => g k i)} ∈ u
  | _, .falsum, _, _ =>
    ⟨False.elim, fun h => u.neBot.1 (Filter.empty_mem_iff_bot.1 h)⟩
  | _, .equal t₁ t₂, _, g => by
    change t₁.realize (fun k => (g k : (u : Filter ℕ).Product A)) =
        t₂.realize (fun k => (g k : (u : Filter ℕ).Product A)) ↔ _
    rw [FirstOrder.Language.Ultraproduct.term_realize_cast g t₁,
      FirstOrder.Language.Ultraproduct.term_realize_cast g t₂]
    exact Quotient.eq''
  | _, .rel R ts, _, g => by
    change FirstOrder.Language.Structure.RelMap R
        (fun j => (ts j).realize (fun k => (g k : (u : Filter ℕ).Product A))) ↔ _
    have hts : (fun j => (ts j).realize (fun k => (g k : (u : Filter ℕ).Product A))) =
        fun j => ((fun i => (ts j).realize (fun k => g k i)) : (u : Filter ℕ).Product A) :=
      funext fun j => FirstOrder.Language.Ultraproduct.term_realize_cast g (ts j)
    rw [hts]
    exact FirstOrder.Language.Ultraproduct.realize_formula_cast
      (FirstOrder.Language.Relations.formula R FirstOrder.Language.Term.var)
      (fun j i => (ts j).realize (fun k => g k i))
  | _, .relVar j _, _, _ => Fin.elim0 j
  | _, .imp φ ψ, h, g => by
    simp only [SOFormula.Realize, firstOrder_los_aux A u φ h.1 g, firstOrder_los_aux A u ψ h.2 g]
    exact (Ultrafilter.eventually_imp).symm
  | _, .allFO φ, hφ, g => by
    simp only [SOFormula.Realize]
    refine ⟨fun h => ?_, fun h q => ?_⟩
    · by_contra hnot
      have hcompl : {i : ℕ | ¬ ∀ x : A i, φ.Realize (A i) ⟨⟩
          (Fin.cons x (fun k => g k i))} ∈ u :=
        (u.mem_or_compl_mem _).resolve_left hnot
      have hsel : ∀ i : ℕ, ∃ x : A i,
          (¬ ∀ y : A i, φ.Realize (A i) ⟨⟩ (Fin.cons y (fun k => g k i))) →
            ¬ φ.Realize (A i) ⟨⟩ (Fin.cons x (fun k => g k i)) := fun i => by
        by_cases hi : ∀ y : A i, φ.Realize (A i) ⟨⟩ (Fin.cons y (fun k => g k i))
        · exact ⟨Classical.arbitrary (A i), fun hni => False.elim (hni hi)⟩
        · have hex : ∃ x : A i, ¬ φ.Realize (A i) ⟨⟩ (Fin.cons x (fun k => g k i)) :=
            Classical.byContradiction fun hne => hi fun y =>
              Classical.byContradiction fun hny => hne ⟨y, hny⟩
          obtain ⟨x, hx⟩ := hex
          exact ⟨x, fun _ => hx⟩
      choose x hx using hsel
      let gx : Fin _ → ∀ i, A i := fun k => Fin.cases x g k
      have hcons : @Fin.cons _ (fun _ => (u : Filter ℕ).Product A)
          (x : (u : Filter ℕ).Product A)
          (fun k => (g k : (u : Filter ℕ).Product A)) =
          fun k => (gx k : (u : Filter ℕ).Product A) :=
        funext fun k => Fin.cases rfl (fun _ => rfl) k
      have hconsi : ∀ i, (fun k => gx k i) = Fin.cons (x i) (fun k => g k i) :=
        fun i => funext fun k => Fin.cases rfl (fun _ => rfl) k
      have hall := h (x : (u : Filter ℕ).Product A)
      rw [hcons, firstOrder_los_aux A u φ hφ gx] at hall
      simp only [hconsi] at hall
      obtain ⟨i, hi1, hi2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hcompl hall)
      exact hx i hi1 hi2
    · refine Quotient.inductionOn q fun x => ?_
      change φ.Realize ((u : Filter ℕ).Product A) ⟨⟩
        (Fin.cons (x : (u : Filter ℕ).Product A) (fun k => (g k : (u : Filter ℕ).Product A)))
      let gx : Fin _ → ∀ i, A i := fun k => Fin.cases x g k
      have hcons : @Fin.cons _ (fun _ => (u : Filter ℕ).Product A)
          (x : (u : Filter ℕ).Product A)
          (fun k => (g k : (u : Filter ℕ).Product A)) =
          fun k => (gx k : (u : Filter ℕ).Product A) :=
        funext fun k => Fin.cases rfl (fun _ => rfl) k
      have hconsi : ∀ i, (fun k => gx k i) = Fin.cons (x i) (fun k => g k i) :=
        fun i => funext fun k => Fin.cases rfl (fun _ => rfl) k
      rw [hcons, firstOrder_los_aux A u φ hφ gx]
      refine Filter.mem_of_superset h fun i hi => ?_
      change φ.Realize (A i) (empEnv (A i)) (fun k => gx k i)
      rw [hconsi i]
      exact hi (x i)
  | _, .allSO _ _, h, _ => False.elim h
  | _, .exSO _ _, h, _ => False.elim h

/-- Los's theorem for the `Σ^1_0` (first-order) fragment of second-order logic: every `Σ^1_0`
sentence is L-clopen on both `βℕ` and `βℕ \ ℕ` with respect to every sequence of nonempty
`L`-structures. -/
theorem firstOrder_isLClopen {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] [∀ i, Nonempty (A i)] (φ : SOSentence L) (hφ : φ.IsSigma1 0) :
    UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u} ∧
      IsLClopen A φ ∧ IsLClopenNonprincipal A φ := by
  have heq : UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u} := by
    ext u
    have h0 : (fun k : Fin 0 => ((Fin.elim0 k : ∀ i, A i) : (u : Filter ℕ).Product A)) =
        Fin.elim0 := funext fun k => Fin.elim0 k
    have h1 : ∀ i : ℕ, (fun k : Fin 0 => (Fin.elim0 k : ∀ j, A j) i) = Fin.elim0 :=
      fun _ => funext fun k => Fin.elim0 k
    have hlos := firstOrder_los_aux A u φ hφ Fin.elim0
    simp only [h0, h1] at hlos
    exact hlos
  have hcl : IsLClopen A φ := by rw [IsLClopen, heq]; exact basic_isClopen _
  exact ⟨heq, hcl, isLClopen_imp_nonprincipal A hcl⟩

private def elimSubsingleton {L : FirstOrder.Language.{u, v}} :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → (Fin ctx.length → Bool) → SOFormula L [] m
  | _, _, .falsum, _ => .falsum
  | _, _, .equal t₁ t₂, _ => .equal t₁ t₂
  | _, _, .rel R ts, _ => .rel R ts
  | _, _, .relVar j _, b => if b j then SOFormula.falsum.neg else .falsum
  | _, _, .imp φ ψ, b => .imp (elimSubsingleton φ b) (elimSubsingleton ψ b)
  | _, _, .allFO φ, b => .allFO (elimSubsingleton φ b)
  | _, _, .allSO _ φ, b =>
      (elimSubsingleton φ (Fin.cons false b)).conj (elimSubsingleton φ (Fin.cons true b))
  | _, _, .exSO _ φ, b =>
      (elimSubsingleton φ (Fin.cons false b)).disj (elimSubsingleton φ (Fin.cons true b))

private theorem elimSubsingleton_isFirstOrder {L : FirstOrder.Language.{u, v}} :
    ∀ {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx m) (b : Fin ctx.length → Bool),
      (elimSubsingleton φ b).IsFirstOrder
  | _, _, .falsum, _ => trivial
  | _, _, .equal _ _, _ => trivial
  | _, _, .rel _ _, _ => trivial
  | _, _, .relVar j _, b => by
    simp only [elimSubsingleton]
    cases b j <;> exact by simp only [Bool.false_eq_true, ↓reduceIte, SOFormula.neg,
      SOFormula.IsFirstOrder, and_self]
  | _, _, .imp φ ψ, b =>
    ⟨elimSubsingleton_isFirstOrder φ b, elimSubsingleton_isFirstOrder ψ b⟩
  | _, _, .allFO φ, b => elimSubsingleton_isFirstOrder φ b
  | _, _, .allSO _ φ, b =>
    ⟨⟨elimSubsingleton_isFirstOrder φ _, ⟨elimSubsingleton_isFirstOrder φ _, trivial⟩⟩, trivial⟩
  | _, _, .exSO _ φ, b =>
    ⟨⟨elimSubsingleton_isFirstOrder φ _, trivial⟩, elimSubsingleton_isFirstOrder φ _⟩

private theorem elimSubsingleton_realize {L : FirstOrder.Language.{u, v}} (M : Type w)
    [L.Structure M] [Nonempty M] [Subsingleton M] :
    ∀ {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx m) (env : RelEnv M ctx)
      (b : Fin ctx.length → Bool)
      (_ : ∀ j : Fin ctx.length, b j = true ↔ (env.get j).Nonempty) (v : Fin m → M),
      (elimSubsingleton φ b).Realize M ⟨⟩ v ↔ φ.Realize M env v
  | _, _, .falsum, _, _, _, _ => Iff.rfl
  | _, _, .equal _ _, _, _, _, _ => Iff.rfl
  | _, _, .rel _ _, _, _, _, _ => Iff.rfl
  | _, _, .relVar j ts, env, b, hb, v => by
    have hmem : (fun i => (ts i).realize v) ∈ env.get j ↔ (env.get j).Nonempty :=
      ⟨fun h => ⟨_, h⟩, fun ⟨g, hg⟩ => by
        have heq : (fun i => (ts i).realize v) = g := funext fun _ => Subsingleton.elim _ _
        exact heq ▸ hg⟩
    rw [SOFormula.Realize, hmem, ← hb j, elimSubsingleton]
    cases b j
    · exact ⟨False.elim, fun h => Bool.false_ne_true h⟩
    · exact ⟨fun _ => rfl, fun _ => False.elim⟩
  | _, _, .imp φ ψ, env, b, hb, v =>
    imp_congr (elimSubsingleton_realize M φ env b hb v)
      (elimSubsingleton_realize M ψ env b hb v)
  | _, _, .allFO φ, env, b, hb, v =>
    forall_congr' fun x => elimSubsingleton_realize M φ env b hb (Fin.cons x v)
  | ctx, _, .allSO r φ, env, b, hb, v => by
    change SOFormula.Realize M ((elimSubsingleton φ (Fin.cons false b)).conj
      (elimSubsingleton φ (Fin.cons true b))) (empEnv M) v ↔ ∀ S, φ.Realize M (S, env) v
    rw [conj_realize]
    have hbf : ∀ S : Set (Fin r → M), ¬ S.Nonempty →
        ∀ j : Fin (r :: ctx).length,
          (Fin.cons false b : Fin ((r :: ctx).length) → Bool) j = true ↔ (RelEnv.get (ctx :=
            r :: ctx) (S, env) j).Nonempty := fun S hS j =>
      Fin.cases ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (hS h)⟩
        (fun k => hb k) j
    have hbt : ∀ S : Set (Fin r → M), S.Nonempty →
        ∀ j : Fin (r :: ctx).length,
          (Fin.cons true b : Fin ((r :: ctx).length) → Bool) j = true ↔ (RelEnv.get (ctx :=
            r :: ctx) (S, env) j).Nonempty := fun S hS j =>
      Fin.cases ⟨fun _ => hS, fun _ => rfl⟩ (fun k => hb k) j
    refine ⟨fun ⟨hf, ht⟩ S => ?_, fun hall => ?_⟩
    · by_cases hS : S.Nonempty
      · exact (elimSubsingleton_realize M φ (S, env) _ (hbt S hS) v).1 ht
      · exact (elimSubsingleton_realize M φ (S, env) _ (hbf S hS) v).1 hf
    · exact ⟨(elimSubsingleton_realize M φ (∅, env) _
          (hbf ∅ Set.not_nonempty_empty) v).2 (hall ∅),
        (elimSubsingleton_realize M φ (Set.univ, env) _
          (hbt Set.univ ⟨fun _ => Classical.arbitrary M, trivial⟩) v).2 (hall Set.univ)⟩
  | ctx, _, .exSO r φ, env, b, hb, v => by
    change SOFormula.Realize M ((elimSubsingleton φ (Fin.cons false b)).disj
      (elimSubsingleton φ (Fin.cons true b))) (empEnv M) v ↔ ∃ S, φ.Realize M (S, env) v
    rw [disj_realize]
    have hbf : ∀ S : Set (Fin r → M), ¬ S.Nonempty →
        ∀ j : Fin (r :: ctx).length,
          (Fin.cons false b : Fin ((r :: ctx).length) → Bool) j = true ↔ (RelEnv.get (ctx :=
            r :: ctx) (S, env) j).Nonempty := fun S hS j =>
      Fin.cases ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (hS h)⟩
        (fun k => hb k) j
    have hbt : ∀ S : Set (Fin r → M), S.Nonempty →
        ∀ j : Fin (r :: ctx).length,
          (Fin.cons true b : Fin ((r :: ctx).length) → Bool) j = true ↔ (RelEnv.get (ctx :=
            r :: ctx) (S, env) j).Nonempty := fun S hS j =>
      Fin.cases ⟨fun _ => hS, fun _ => rfl⟩ (fun k => hb k) j
    refine ⟨fun h => h.elim
        (fun hf => ⟨∅, (elimSubsingleton_realize M φ (∅, env) _
          (hbf ∅ Set.not_nonempty_empty) v).1 hf⟩)
        (fun ht => ⟨Set.univ, (elimSubsingleton_realize M φ (Set.univ, env) _
          (hbt Set.univ ⟨fun _ => Classical.arbitrary M, trivial⟩) v).1 ht⟩),
      fun ⟨S, hS⟩ => ?_⟩
    by_cases hne : S.Nonempty
    · exact Or.inr ((elimSubsingleton_realize M φ (S, env) _ (hbt S hne) v).2 hS)
    · exact Or.inl ((elimSubsingleton_realize M φ (S, env) _ (hbf S hne) v).2 hS)

/-- Every second-order sentence is L-clopen on both `βℕ` and `βℕ \ ℕ` with respect to any sequence
of one-element `L`-structures (satisfying full second-order Los transfer). -/
theorem subsingleton_isLClopen {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] [∀ i, Nonempty (A i)] [∀ i, Subsingleton (A i)]
    (φ : SOSentence L) :
    UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u} ∧
      IsLClopen A φ ∧ IsLClopenNonprincipal A φ := by
  let ψ : SOSentence L := elimSubsingleton φ Fin.elim0
  have hψ : ψ.IsSigma1 0 := elimSubsingleton_isFirstOrder φ Fin.elim0
  have hsub : ∀ u : Ultrafilter ℕ, Subsingleton ((u : Filter ℕ).Product A) := fun u =>
    ⟨fun p q => Quotient.inductionOn₂ p q fun f g =>
      Quotient.sound (Filter.Eventually.of_forall fun i => Subsingleton.elim (f i) (g i))⟩
  have htr : UltraproductTruthSet A φ = UltraproductTruthSet A ψ := Set.ext fun u => by
    have _ : Subsingleton ((u : Filter ℕ).Product A) := hsub u
    exact (elimSubsingleton_realize ((u : Filter ℕ).Product A) φ ⟨⟩ Fin.elim0
      (fun j => Fin.elim0 j) Fin.elim0).symm
  have hfac : {i : ℕ | φ.Realize (A i)} = {i : ℕ | ψ.Realize (A i)} := Set.ext fun i =>
    (elimSubsingleton_realize (A i) φ ⟨⟩ Fin.elim0
      (fun j => Fin.elim0 j) Fin.elim0).symm
  obtain ⟨heq, hcl, hnp⟩ := firstOrder_isLClopen A ψ hψ
  refine ⟨htr.trans (heq.trans (by rw [hfac])), ?_, ?_⟩
  · rwa [IsLClopen, htr]
  · have hntr : NonprincipalTruthSet A φ = NonprincipalTruthSet A ψ :=
      Set.ext fun u => Set.ext_iff.1 htr u.1
    rwa [IsLClopenNonprincipal, hntr]

/-! ## Section 5: Pure-Equality Named First-Order and Strict Prenex Compiler -/

private inductive NFO : List ℕ → Type
  | falsum {ctx : List ℕ} : NFO ctx
  | eq {ctx : List ℕ} : ℕ → ℕ → NFO ctx
  | app {ctx : List ℕ} (j : Fin ctx.length) : (Fin (ctx.get j) → ℕ) → NFO ctx
  | imp {ctx : List ℕ} : NFO ctx → NFO ctx → NFO ctx
  | all {ctx : List ℕ} : ℕ → NFO ctx → NFO ctx

private def NFO.neg {ctx : List ℕ} (φ : NFO ctx) : NFO ctx := φ.imp .falsum
private def NFO.top {ctx : List ℕ} : NFO ctx := NFO.falsum.neg
private def NFO.conj {ctx : List ℕ} (φ ψ : NFO ctx) : NFO ctx := (φ.imp ψ.neg).neg
private def NFO.disj {ctx : List ℕ} (φ ψ : NFO ctx) : NFO ctx := φ.neg.imp ψ
private def NFO.iff {ctx : List ℕ} (φ ψ : NFO ctx) : NFO ctx := (φ.imp ψ).conj (ψ.imp φ)
private def NFO.ex {ctx : List ℕ} (x : ℕ) (φ : NFO ctx) : NFO ctx := (φ.neg.all x).neg

private def NFO.eval {M : Type w} {ctx : List ℕ} (env : RelEnv M ctx) :
    NFO ctx → (ℕ → M) → Prop
  | .falsum, _ => False
  | .eq x y, v => v x = v y
  | .app j xs, v => (fun i => v (xs i)) ∈ env.get j
  | .imp φ ψ, v => φ.eval env v → ψ.eval env v
  | .all x φ, v => ∀ a : M, φ.eval env (Function.update v x a)

private theorem NFO.eval_conj {M : Type w} {ctx : List ℕ} (env : RelEnv M ctx)
    (φ ψ : NFO ctx) (v : ℕ → M) :
    (φ.conj ψ).eval env v ↔ φ.eval env v ∧ ψ.eval env v := by
  simp only [NFO.conj, NFO.neg, NFO.eval]
  exact ⟨fun h => Classical.byContradiction fun h' => h fun hp hq => h' ⟨hp, hq⟩,
    fun ⟨hp, hq⟩ h => h hp hq⟩

private theorem NFO.eval_disj {M : Type w} {ctx : List ℕ} (env : RelEnv M ctx)
    (φ ψ : NFO ctx) (v : ℕ → M) :
    (φ.disj ψ).eval env v ↔ φ.eval env v ∨ ψ.eval env v := by
  simp only [NFO.disj, NFO.neg, NFO.eval]
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr h,
    fun h hnp => h.elim (fun hp => False.elim (hnp hp)) id⟩

private theorem NFO.eval_iff {M : Type w} {ctx : List ℕ} (env : RelEnv M ctx)
    (φ ψ : NFO ctx) (v : ℕ → M) :
    (φ.iff ψ).eval env v ↔ (φ.eval env v ↔ ψ.eval env v) := by
  simp only [NFO.iff, NFO.eval_conj, NFO.eval]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem NFO.eval_ex {M : Type w} {ctx : List ℕ} (env : RelEnv M ctx)
    (x : ℕ) (φ : NFO ctx) (v : ℕ → M) :
    (φ.ex x).eval env v ↔ ∃ a : M, φ.eval env (Function.update v x a) := by
  simp only [NFO.ex, NFO.neg, NFO.eval]
  exact ⟨fun h => Classical.byContradiction fun h' => h fun a ha => h' ⟨a, ha⟩,
    fun ⟨a, ha⟩ h => h a ha⟩

private def lookupVar : (vars : List ℕ) → ℕ → Fin (vars.length + 1)
  | [], _ => 0
  | y :: ys, x => if x = y then 0 else (lookupVar ys x).succ

private theorem lookupVar_cons {M : Type w} (vars : List ℕ) (v : Fin (vars.length + 1) → M)
    (y : ℕ) (a : M) (x : ℕ) :
    (Fin.cons a v : Fin ((y :: vars).length + 1) → M) (lookupVar (y :: vars) x) =
      Function.update (fun z => v (lookupVar vars z)) y a x := by
  by_cases h : x = y
  · subst h
    change (Fin.cons a v : Fin (vars.length + 2) → M) (if x = x then 0 else _) = _
    rw [if_pos rfl, Function.update_self]; rfl
  · change (Fin.cons a v : Fin (vars.length + 2) → M)
      (if x = y then 0 else (lookupVar vars x).succ) = _
    rw [if_neg h, Function.update_of_ne h]; rfl

private def NFO.toSOAux (L : FirstOrder.Language.{u, v}) {ctx : List ℕ} :
    NFO ctx → (vars : List ℕ) → SOFormula L ctx (vars.length + 1)
  | .falsum, _ => .falsum
  | .eq x y, vars => .equal (.var (lookupVar vars x)) (.var (lookupVar vars y))
  | .app j xs, vars => .relVar j (fun i => .var (lookupVar vars (xs i)))
  | .imp φ ψ, vars => .imp (φ.toSOAux L vars) (ψ.toSOAux L vars)
  | .all x φ, vars => .allFO (φ.toSOAux L (x :: vars))

private def NFO.toSO (L : FirstOrder.Language.{u, v}) {ctx : List ℕ} (φ : NFO ctx) :
    SOFormula L ctx 0 :=
  .allFO (φ.toSOAux L [])

private theorem NFO.toSOAux_meta (L : FirstOrder.Language.{u, v}) {ctx : List ℕ} :
    ∀ (φ : NFO ctx) (vars : List ℕ),
      (φ.toSOAux L vars).IsFirstOrder ∧
        (φ.toSOAux L vars).HasPosArities ∧
        (φ.toSOAux L vars).IsPureEquality
  | .falsum, _ => ⟨trivial, trivial, trivial⟩
  | .eq _ _, _ => ⟨trivial, trivial, trivial⟩
  | .app _ xs, vars => ⟨trivial, trivial, fun i => ⟨lookupVar vars (xs i), rfl⟩⟩
  | .imp φ ψ, vars =>
    ⟨⟨(φ.toSOAux_meta L vars).1, (ψ.toSOAux_meta L vars).1⟩,
      ⟨(φ.toSOAux_meta L vars).2.1, (ψ.toSOAux_meta L vars).2.1⟩,
      ⟨(φ.toSOAux_meta L vars).2.2, (ψ.toSOAux_meta L vars).2.2⟩⟩
  | .all x φ, vars => φ.toSOAux_meta L (x :: vars)

private theorem NFO.toSO_meta (L : FirstOrder.Language.{u, v}) {ctx : List ℕ} (φ : NFO ctx) :
    (φ.toSO L).IsFirstOrder ∧ (φ.toSO L).HasPosArities ∧ (φ.toSO L).IsPureEquality :=
  φ.toSOAux_meta L []

private theorem NFO.toSOAux_realize {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {ctx : List ℕ} (env : RelEnv M ctx) :
    ∀ (φ : NFO ctx) (vars : List ℕ) (v : Fin (vars.length + 1) → M),
      (φ.toSOAux L vars).Realize M env v ↔ φ.eval env (fun z => v (lookupVar vars z))
  | .falsum, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .app _ _, _, _ => Iff.rfl
  | .imp φ ψ, vars, v =>
    imp_congr (NFO.toSOAux_realize env φ vars v) (NFO.toSOAux_realize env ψ vars v)
  | .all x φ, vars, v =>
    forall_congr' fun a => by
      rw [NFO.toSOAux_realize env φ (x :: vars) (Fin.cons a v)]
      have heq : (fun z => (Fin.cons a v : Fin ((x :: vars).length + 1) → M)
          (lookupVar (x :: vars) z)) =
          Function.update (fun z => v (lookupVar vars z)) x a :=
        funext (lookupVar_cons vars v x a)
      rw [heq]

private theorem NFO.toSO_realize {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {ctx : List ℕ} (env : RelEnv M ctx) (φ : NFO ctx) :
    (φ.toSO L).Realize M env Fin.elim0 ↔ ∀ d : M, φ.eval env (fun _ => d) :=
  forall_congr' fun d => NFO.toSOAux_realize env φ [] (Fin.cons d Fin.elim0)

private def revP : List ℕ → List ℕ → List ℕ
  | [], ctx => ctx
  | r :: bs, ctx => revP bs (r :: ctx)

private def wrapExBlock {L : FirstOrder.Language.{u, v}} :
    (bs : List ℕ) → {ctx : List ℕ} → SOFormula L (revP bs ctx) 0 → SOFormula L ctx 0
  | [], _, φ => φ
  | r :: bs, _, φ => .exSO r (wrapExBlock bs φ)

private def wrapAllBlock {L : FirstOrder.Language.{u, v}} :
    (bs : List ℕ) → {ctx : List ℕ} → SOFormula L (revP bs ctx) 0 → SOFormula L ctx 0
  | [], _, φ => φ
  | r :: bs, _, φ => .allSO r (wrapAllBlock bs φ)

private def appRev {M : Type w} :
    (bs : List ℕ) → {ctx : List ℕ} → RelEnv M bs → RelEnv M ctx → RelEnv M (revP bs ctx)
  | [], _, _, env => env
  | _ :: bs, _, (S, benv), env => appRev bs benv (S, env)

private theorem relEnv_nonempty (M : Type w) : ∀ ctx : List ℕ, Nonempty (RelEnv M ctx)
  | [] => ⟨PUnit.unit⟩
  | _ :: ctx => let ⟨e⟩ := relEnv_nonempty M ctx; ⟨(∅, e)⟩

private theorem wrapExBlock_realize {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] :
    ∀ (bs : List ℕ) {ctx : List ℕ} (φ : SOFormula L (revP bs ctx) 0) (env : RelEnv M ctx),
      (wrapExBlock bs φ).Realize M env Fin.elim0 ↔
        ∃ benv : RelEnv M bs, φ.Realize M (appRev bs benv env) Fin.elim0
  | [], _, _, _ => ⟨fun h => ⟨PUnit.unit, h⟩, fun ⟨_, h⟩ => h⟩
  | r :: bs, _, φ, env => by
    simp only [wrapExBlock, SOFormula.Realize]
    exact ⟨fun ⟨S, hS⟩ =>
        let ⟨benv, hb⟩ := (wrapExBlock_realize bs φ (S, env)).1 hS
        ⟨(S, benv), hb⟩,
      fun ⟨⟨S, benv⟩, hb⟩ => ⟨S, (wrapExBlock_realize bs φ (S, env)).2 ⟨benv, hb⟩⟩⟩

private theorem wrapAllBlock_realize {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] :
    ∀ (bs : List ℕ) {ctx : List ℕ} (φ : SOFormula L (revP bs ctx) 0) (env : RelEnv M ctx),
      (wrapAllBlock bs φ).Realize M env Fin.elim0 ↔
        ∀ benv : RelEnv M bs, φ.Realize M (appRev bs benv env) Fin.elim0
  | [], _, _, _ => ⟨fun h _ => h, fun h => h PUnit.unit⟩
  | r :: bs, _, φ, env => by
    simp only [wrapAllBlock, SOFormula.Realize]
    exact ⟨fun h ⟨S, benv⟩ => (wrapAllBlock_realize bs φ (S, env)).1 (h S) benv,
      fun h S => (wrapAllBlock_realize bs φ (S, env)).2 fun benv => h (S, benv)⟩

private theorem wrapExBlock_isSigma1 {L : FirstOrder.Language.{u, v}} (n : ℕ) :
    ∀ (bs : List ℕ) {ctx : List ℕ} (φ : SOFormula L (revP bs ctx) 0),
      φ.IsPi1 n → (wrapExBlock bs φ).IsSigma1 (n + 1)
  | [], _, _, h => .base h
  | r :: bs, _, φ, h => .exSO r (wrapExBlock_isSigma1 n bs φ h)

private theorem wrapAllBlock_isPi1 {L : FirstOrder.Language.{u, v}} (n : ℕ) :
    ∀ (bs : List ℕ) {ctx : List ℕ} (φ : SOFormula L (revP bs ctx) 0),
      φ.IsSigma1 n → (wrapAllBlock bs φ).IsPi1 (n + 1)
  | [], _, _, h => .base h
  | r :: bs, _, φ, h => .allSO r (wrapAllBlock_isPi1 n bs φ h)

private theorem wrapExBlock_posPure {L : FirstOrder.Language.{u, v}} :
    ∀ (bs : List ℕ) (_ : ∀ r ∈ bs, 0 < r) {ctx : List ℕ}
      (φ : SOFormula L (revP bs ctx) 0),
      φ.HasPosArities → φ.IsPureEquality →
        (wrapExBlock bs φ).HasPosArities ∧ (wrapExBlock bs φ).IsPureEquality
  | [], _, _, _, hp, he => ⟨hp, he⟩
  | r :: bs, hbs, _, φ, hp, he =>
    let ih := wrapExBlock_posPure bs (fun x hx => hbs x (List.mem_cons_of_mem r hx)) φ hp he
    ⟨⟨hbs r List.mem_cons_self, ih.1⟩, ih.2⟩

private theorem wrapAllBlock_posPure {L : FirstOrder.Language.{u, v}} :
    ∀ (bs : List ℕ) (_ : ∀ r ∈ bs, 0 < r) {ctx : List ℕ}
      (φ : SOFormula L (revP bs ctx) 0),
      φ.HasPosArities → φ.IsPureEquality →
        (wrapAllBlock bs φ).HasPosArities ∧ (wrapAllBlock bs φ).IsPureEquality
  | [], _, _, _, hp, he => ⟨hp, he⟩
  | r :: bs, hbs, _, φ, hp, he =>
    let ih := wrapAllBlock_posPure bs (fun x hx => hbs x (List.mem_cons_of_mem r hx)) φ hp he
    ⟨⟨hbs r List.mem_cons_self, ih.1⟩, ih.2⟩

private def bCtx : List (List ℕ) → List ℕ → List ℕ
  | [], ctx => ctx
  | bs :: rest, ctx => bCtx rest (revP bs ctx)

private def BlocksEnv (M : Type w) : List (List ℕ) → Type w
  | [] => PUnit
  | bs :: rest => RelEnv M bs × BlocksEnv M rest

private def flatBEnv {M : Type w} :
    (blocks : List (List ℕ)) → {ctx : List ℕ} →
      BlocksEnv M blocks → RelEnv M ctx → RelEnv M (bCtx blocks ctx)
  | [], _, _, env => env
  | bs :: rest, _, (benv, renv), env => flatBEnv rest renv (appRev bs benv env)

private def evB {M : Type w} :
    Bool → (blocks : List (List ℕ)) → (BlocksEnv M blocks → Prop) → Prop
  | _, [], P => P ⟨⟩
  | true, bs :: rest, P => ∃ benv : RelEnv M bs, evB false rest (fun r => P (benv, r))
  | false, bs :: rest, P => ∀ benv : RelEnv M bs, evB true rest (fun r => P (benv, r))

private def compileBlocks {L : FirstOrder.Language.{u, v}} :
    Bool → (blocks : List (List ℕ)) → {ctx : List ℕ} →
      SOFormula L (bCtx blocks ctx) 0 → SOFormula L ctx 0
  | _, [], _, φ => φ
  | true, bs :: rest, _, φ => wrapExBlock bs (compileBlocks false rest φ)
  | false, bs :: rest, _, φ => wrapAllBlock bs (compileBlocks true rest φ)

private theorem compileBlocks_isSigma1 {L : FirstOrder.Language.{u, v}} :
    ∀ (blocks : List (List ℕ)) {ctx : List ℕ} (φ : SOFormula L (bCtx blocks ctx) 0),
      φ.IsFirstOrder →
        (compileBlocks true blocks φ).IsSigma1 blocks.length ∧
          (compileBlocks false blocks φ).IsPi1 blocks.length
  | [], _, _, h => ⟨h, h⟩
  | bs :: rest, _, φ, h =>
    ⟨wrapExBlock_isSigma1 rest.length bs _ (compileBlocks_isSigma1 rest φ h).2,
      wrapAllBlock_isPi1 rest.length bs _ (compileBlocks_isSigma1 rest φ h).1⟩

private theorem compileBlocks_posPure {L : FirstOrder.Language.{u, v}} :
    ∀ (b : Bool) (blocks : List (List ℕ)) (_ : ∀ bs ∈ blocks, ∀ r ∈ bs, 0 < r)
      {ctx : List ℕ} (φ : SOFormula L (bCtx blocks ctx) 0),
      φ.HasPosArities → φ.IsPureEquality →
        (compileBlocks b blocks φ).HasPosArities ∧ (compileBlocks b blocks φ).IsPureEquality
  | _, [], _, _, _, hp, he => ⟨hp, he⟩
  | true, bs :: rest, hpos, _, φ, hp, he =>
    let ih := compileBlocks_posPure false rest
      (fun x hx => hpos x (List.mem_cons_of_mem bs hx)) φ hp he
    wrapExBlock_posPure bs (hpos bs List.mem_cons_self) _ ih.1 ih.2
  | false, bs :: rest, hpos, _, φ, hp, he =>
    let ih := compileBlocks_posPure true rest
      (fun x hx => hpos x (List.mem_cons_of_mem bs hx)) φ hp he
    wrapAllBlock_posPure bs (hpos bs List.mem_cons_self) _ ih.1 ih.2

private theorem compileBlocks_realize {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] :
    ∀ (b : Bool) (blocks : List (List ℕ)) {ctx : List ℕ}
      (φ : SOFormula L (bCtx blocks ctx) 0) (env : RelEnv M ctx),
      (compileBlocks b blocks φ).Realize M env Fin.elim0 ↔
        evB b blocks (fun B => φ.Realize M (flatBEnv blocks B env) Fin.elim0)
  | _, [], _, _, _ => Iff.rfl
  | true, bs :: rest, _, φ, env =>
    (wrapExBlock_realize bs _ env).trans
      (exists_congr fun benv => compileBlocks_realize false rest φ (appRev bs benv env))
  | false, bs :: rest, _, φ, env =>
    (wrapAllBlock_realize bs _ env).trans
      (forall_congr' fun benv => compileBlocks_realize true rest φ (appRev bs benv env))

private def toPrenex (L : FirstOrder.Language.{u, v}) (b : Bool)
    (blocks : List (List ℕ)) (mat : NFO (bCtx blocks [])) : SOSentence L :=
  compileBlocks b blocks (mat.toSO L)

private theorem toPrenexSentence_isSigma1 (L : FirstOrder.Language.{u, v})
    (blocks : List (List ℕ)) (hpos : ∀ bs ∈ blocks, ∀ r ∈ bs, 0 < r)
    (mat : NFO (bCtx blocks [])) :
    (toPrenex L true blocks mat).IsSigma1 blocks.length ∧
      (toPrenex L true blocks mat).HasPosArities ∧
      (toPrenex L true blocks mat).IsPureEquality :=
  ⟨(compileBlocks_isSigma1 blocks _ (mat.toSO_meta L).1).1,
    compileBlocks_posPure true blocks hpos _ (mat.toSO_meta L).2.1 (mat.toSO_meta L).2.2⟩

private theorem toPrenexSentence_isPi1 (L : FirstOrder.Language.{u, v})
    (blocks : List (List ℕ)) (hpos : ∀ bs ∈ blocks, ∀ r ∈ bs, 0 < r)
    (mat : NFO (bCtx blocks [])) :
    (toPrenex L false blocks mat).IsPi1 blocks.length ∧
      (toPrenex L false blocks mat).HasPosArities ∧
      (toPrenex L false blocks mat).IsPureEquality :=
  ⟨(compileBlocks_isSigma1 blocks _ (mat.toSO_meta L).1).2,
    compileBlocks_posPure false blocks hpos _ (mat.toSO_meta L).2.1 (mat.toSO_meta L).2.2⟩

private theorem toPrenexSentence_realize {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] (b : Bool) (blocks : List (List ℕ)) (mat : NFO (bCtx blocks [])) :
    (toPrenex L b blocks mat).Realize M ↔
      evB b blocks
        (fun B => ∀ d : M, mat.eval (flatBEnv blocks B (empEnv M))
          (fun _ => d)) :=
  (compileBlocks_realize b blocks (mat.toSO L) ⟨⟩).trans
    (by
      have hcongr : ∀ (b' : Bool) (bl : List (List ℕ)) (P Q : BlocksEnv M bl → Prop),
          (∀ B, P B ↔ Q B) → (evB b' bl P ↔ evB b' bl Q) := by
        intro b' bl
        induction bl generalizing b' with
        | nil => exact fun _ _ h => h ⟨⟩
        | cons bs rest ih =>
          intro P Q h
          cases b'
          · exact forall_congr' fun benv => ih true _ _ fun r => h (benv, r)
          · exact exists_congr fun benv => ih false _ _ fun r => h (benv, r)
      exact hcongr b blocks _ _ fun B =>
        NFO.toSO_realize (flatBEnv blocks B (empEnv M)) mat)

private theorem evalBlocks_congr {M : Type w} :
    ∀ (b : Bool) (blocks : List (List ℕ)) {P Q : BlocksEnv M blocks → Prop},
      (∀ B, P B ↔ Q B) → (evB b blocks P ↔ evB b blocks Q)
  | _, [], _, _, h => h ⟨⟩
  | true, _ :: rest, _, _, h =>
    exists_congr fun benv => evalBlocks_congr false rest fun r => h (benv, r)
  | false, _ :: rest, _, _, h =>
    forall_congr' fun benv => evalBlocks_congr true rest fun r => h (benv, r)

private theorem evalBlocks_neg {M : Type w} :
    ∀ (b : Bool) (blocks : List (List ℕ)) (P : BlocksEnv M blocks → Prop),
      evB (!b) blocks (fun B => ¬ P B) ↔ ¬ evB b blocks P
  | _, [], _ => Iff.rfl
  | true, _ :: rest, P => by
    simp only [Bool.not_true, evB, not_exists]
    exact forall_congr' fun benv => evalBlocks_neg false rest (fun r => P (benv, r))
  | false, bs :: rest, P => by
    simp only [Bool.not_false, evB]
    refine ⟨fun ⟨benv, hb⟩ hall => (evalBlocks_neg true rest _).1 hb (hall benv), fun h => ?_⟩
    have hex : ∃ benv : RelEnv M bs, ¬ evB true rest (fun r => P (benv, r)) :=
      Classical.byContradiction fun hne => h fun benv =>
        Classical.byContradiction fun hnb => hne ⟨benv, hnb⟩
    obtain ⟨benv, hb⟩ := hex
    exact ⟨benv, (evalBlocks_neg true rest _).2 hb⟩

private def NFO.reindex {ctx₁ ctx₂ : List ℕ} (f : Fin ctx₁.length → Fin ctx₂.length)
    (hf : ∀ j, ctx₂.get (f j) = ctx₁.get j) : NFO ctx₁ → NFO ctx₂
  | .falsum => .falsum
  | .eq x y => .eq x y
  | .app j xs => .app (f j) (fun i => xs (Fin.cast (hf j) i))
  | .imp φ ψ => .imp (φ.reindex f hf) (ψ.reindex f hf)
  | .all x φ => .all x (φ.reindex f hf)

private theorem NFO.eval_reindex {M : Type w} {ctx₁ ctx₂ : List ℕ}
    (f : Fin ctx₁.length → Fin ctx₂.length) (hf : ∀ j, ctx₂.get (f j) = ctx₁.get j)
    (env₁ : RelEnv M ctx₁) (env₂ : RelEnv M ctx₂)
    (henv : ∀ (j : Fin ctx₁.length) (g : Fin (ctx₂.get (f j)) → M),
      g ∈ env₂.get (f j) ↔ (fun i => g (Fin.cast (hf j).symm i)) ∈ env₁.get j) :
    ∀ (φ : NFO ctx₁) (v : ℕ → M), (φ.reindex f hf).eval env₂ v ↔ φ.eval env₁ v
  | .falsum, _ => Iff.rfl
  | .eq _ _, _ => Iff.rfl
  | .app j xs, v => by
    simp only [NFO.reindex, NFO.eval, henv j]
    rfl
  | .imp φ ψ, v =>
    imp_congr (NFO.eval_reindex f hf env₁ env₂ henv φ v)
      (NFO.eval_reindex f hf env₁ env₂ henv ψ v)
  | .all x φ, v =>
    forall_congr' fun a => NFO.eval_reindex f hf env₁ env₂ henv φ (Function.update v x a)

private structure CtxProj (ctx₁ ctx₂ : List ℕ) where
  idx : Fin ctx₁.length → Fin ctx₂.length
  arity_eq : ∀ j, ctx₂.get (idx j) = ctx₁.get j
  proj : ∀ {M : Type w}, RelEnv M ctx₂ → RelEnv M ctx₁
  get_iff : ∀ {M : Type w} (env : RelEnv M ctx₂) (j : Fin ctx₁.length)
      (g : Fin (ctx₂.get (idx j)) → M),
      g ∈ env.get (idx j) ↔ (fun i => g (Fin.cast (arity_eq j).symm i)) ∈ (proj env).get j

private def CtxProj.empty (ctx : List ℕ) : CtxProj.{w} [] ctx where
  idx j := Fin.elim0 j
  arity_eq j := Fin.elim0 j
  proj _ := ⟨⟩
  get_iff _ j := Fin.elim0 j

private def CtxProj.id (ctx : List ℕ) : CtxProj.{w} ctx ctx where
  idx j := j
  arity_eq _ := rfl
  proj env := env
  get_iff _ _ _ := Iff.rfl

private def CtxProj.comp {c₁ c₂ c₃ : List ℕ} (p : CtxProj.{w} c₁ c₂) (q : CtxProj.{w} c₂ c₃) :
    CtxProj.{w} c₁ c₃ where
  idx j := q.idx (p.idx j)
  arity_eq j := (q.arity_eq (p.idx j)).trans (p.arity_eq j)
  proj env := p.proj (q.proj env)
  get_iff env j g := (q.get_iff env (p.idx j) g).trans (p.get_iff (q.proj env) j _)

private def CtxProj.consPair {r : ℕ} {c₁ c₂ : List ℕ}
    (ph : CtxProj.{w} [r] c₂) (pt : CtxProj.{w} c₁ c₂) : CtxProj.{w} (r :: c₁) c₂ where
  idx j := Fin.cases (ph.idx ⟨0, Nat.zero_lt_one⟩) (fun k => pt.idx k) j
  arity_eq j := Fin.cases (ph.arity_eq ⟨0, Nat.zero_lt_one⟩) (fun k => pt.arity_eq k) j
  proj env := ((ph.proj env).1, pt.proj env)
  get_iff env j g := by
    cases j using Fin.cases with
    | zero => exact ph.get_iff env ⟨0, Nat.zero_lt_one⟩ g
    | succ k => exact pt.get_iff env k g

private def CtxProj.tail (r : ℕ) (ctx : List ℕ) : CtxProj.{w} ctx (r :: ctx) where
  idx j := j.succ
  arity_eq _ := rfl
  proj env := env.2
  get_iff _ _ _ := Iff.rfl

private def CtxProj.head (r : ℕ) (ctx : List ℕ) : CtxProj.{w} [r] (r :: ctx) where
  idx _ := ⟨0, Nat.zero_lt_succ _⟩
  arity_eq j := Fin.cases rfl (fun k => Fin.elim0 k) j
  proj env := (env.1, ⟨⟩)
  get_iff _ j _ := by
    cases j using Fin.cases with
    | zero => exact Iff.rfl
    | succ k => exact Fin.elim0 k

private def CtxProj.ofRBase : (bs ctx : List ℕ) → CtxProj.{w} ctx (revP bs ctx)
  | [], ctx => CtxProj.id ctx
  | r :: bs, ctx => (CtxProj.tail r ctx).comp (CtxProj.ofRBase bs (r :: ctx))

private def CtxProj.ofRHead : (bs ctx : List ℕ) → CtxProj.{w} bs (revP bs ctx)
  | [], ctx => CtxProj.empty ctx
  | r :: bs, ctx =>
      CtxProj.consPair
        ((CtxProj.head r ctx).comp (CtxProj.ofRBase bs (r :: ctx)))
        (CtxProj.ofRHead bs (r :: ctx))

private theorem ofRevBase_appendRevEnv {M : Type w} :
    ∀ (bs ctx : List ℕ) (benv : RelEnv M bs) (env : RelEnv M ctx),
      (CtxProj.ofRBase.{w} bs ctx).proj (appRev bs benv env) = env
  | [], _, _, _ => rfl
  | r :: bs, ctx, (S, benv), env => by
    change ((CtxProj.ofRBase.{w} bs (r :: ctx)).proj (appRev bs benv (S, env))).2 = env
    rw [ofRevBase_appendRevEnv bs (r :: ctx) benv (S, env)]

private theorem ofRevHead_appendRevEnv {M : Type w} :
    ∀ (bs ctx : List ℕ) (benv : RelEnv M bs) (env : RelEnv M ctx),
      (CtxProj.ofRHead.{w} bs ctx).proj (appRev bs benv env) = benv
  | [], _, PUnit.unit, _ => rfl
  | r :: bs, ctx, (S, benv), env => by
    change (((CtxProj.ofRBase.{w} bs (r :: ctx)).proj (appRev bs benv (S, env))).1,
      (CtxProj.ofRHead.{w} bs (r :: ctx)).proj (appRev bs benv (S, env))) = (S, benv)
    rw [ofRevBase_appendRevEnv bs (r :: ctx) benv (S, env),
      ofRevHead_appendRevEnv bs (r :: ctx) benv (S, env)]

private def CtxProj.atom {sub full : List ℕ} (p : CtxProj.{w} sub full) (j : Fin sub.length)
    (xs : Fin (sub.get j) → ℕ) : NFO full :=
  .app (p.idx j) (fun i => xs (Fin.cast (p.arity_eq j) i))

private theorem CtxProj.eval_atom {M : Type w} {sub full : List ℕ} (p : CtxProj.{w} sub full)
    (j : Fin sub.length) (xs : Fin (sub.get j) → ℕ) (env : RelEnv M full) (v : ℕ → M) :
    (p.atom j xs).eval env v ↔ (fun i => v (xs i)) ∈ (p.proj env).get j := by
  simp only [CtxProj.atom, NFO.eval, p.get_iff env j]
  rfl

private def CtxProj.ofBBase : (blocks : List (List ℕ)) → (ctx : List ℕ) →
    CtxProj.{w} ctx (bCtx blocks ctx)
  | [], ctx => CtxProj.id ctx
  | bs :: rest, ctx =>
      (CtxProj.ofRBase bs ctx).comp (CtxProj.ofBBase rest (revP bs ctx))

private theorem ofBlocksBase_flatten {M : Type w} :
    ∀ (blocks : List (List ℕ)) (ctx : List ℕ) (B : BlocksEnv M blocks) (env : RelEnv M ctx),
      (CtxProj.ofBBase.{w} blocks ctx).proj (flatBEnv blocks B env) = env
  | [], _, PUnit.unit, _ => rfl
  | bs :: rest, ctx, (benv, renv), env => by
    change (CtxProj.ofRBase.{w} bs ctx).proj
      ((CtxProj.ofBBase.{w} rest (revP bs ctx)).proj
        (flatBEnv rest renv (appRev bs benv env))) = env
    rw [ofBlocksBase_flatten rest _ renv _, ofRevBase_appendRevEnv]

private def CtxProj.ofBHead (bs : List ℕ) (rest : List (List ℕ)) (ctx : List ℕ) :
    CtxProj.{w} bs (bCtx (bs :: rest) ctx) :=
  (CtxProj.ofRHead bs ctx).comp (CtxProj.ofBBase rest (revP bs ctx))

private theorem ofBlocksHead_flatten {M : Type w} (bs : List ℕ) (rest : List (List ℕ))
    (ctx : List ℕ) (benv : RelEnv M bs) (renv : BlocksEnv M rest) (env : RelEnv M ctx) :
    (CtxProj.ofBHead.{w} bs rest ctx).proj (flatBEnv (bs :: rest)
      (benv, renv) env) = benv := by
  change (CtxProj.ofRHead.{w} bs ctx).proj
    ((CtxProj.ofBBase.{w} rest (revP bs ctx)).proj
      (flatBEnv rest renv (appRev bs benv env))) = benv
  rw [ofBlocksBase_flatten, ofRevHead_appendRevEnv]

private def NFO.liftProj {c₁ c₂ : List ℕ} (p : CtxProj c₁ c₂) (φ : NFO c₁) : NFO c₂ :=
  φ.reindex p.idx p.arity_eq

private theorem NFO.eval_liftProj {M : Type w} {c₁ c₂ : List ℕ} (p : CtxProj c₁ c₂)
    (φ : NFO c₁) (env : RelEnv M c₂) (v : ℕ → M) :
    (φ.liftProj p).eval env v ↔ φ.eval (p.proj env) v :=
  NFO.eval_reindex p.idx p.arity_eq (p.proj env) env (p.get_iff env) φ v

/-! ## Section 6: Infiniteness (`Σ^1_1`), Uncountability (`Σ^1_2`), and Well-Ordering -/

private def dedekindInfMat : NFO (bCtx [[2]] []) :=
  let p := CtxProj.ofBHead.{0} [2] [] []
  let R (x y : ℕ) : NFO (bCtx [[2]] []) := p.atom ⟨0, Nat.zero_lt_one⟩ ![x, y]
  let totalF := NFO.all 0 (NFO.ex 1 ((R 0 1).conj (NFO.all 2 ((R 0 2).imp (.eq 2 1)))))
  let injF := NFO.all 0 (NFO.all 1 (NFO.all 2 (((R 0 2).conj (R 1 2)).imp (.eq 0 1))))
  let nonsurjF := NFO.ex 1 (NFO.all 0 (R 0 1).neg)
  totalF.conj (injF.conj nonsurjF)

private def phiInf (L : FirstOrder.Language.{u, v}) : SOSentence L :=
  toPrenex L true [[2]] dedekindInfMat

private theorem phiInf_meta (L : FirstOrder.Language.{u, v}) :
    (phiInf L).IsSigma1 1 ∧ (phiInf L).HasPosArities ∧ (phiInf L).IsPureEquality :=
  toPrenexSentence_isSigma1 L [[2]]
    (by intro bs hbs r hr; simp only [List.mem_singleton] at hbs; subst hbs
        simp only [List.mem_singleton] at hr; omega)
    dedekindInfMat

private theorem fin1_eq {α : Type*} (a : α) (f : Fin 1 → α) (h : f 0 = a) : f = ![a] :=
  funext fun i => Fin.cases h (fun j => Fin.elim0 j) i

private theorem fin2_eq {α : Type*} (a b : α) (f : Fin 2 → α) (h0 : f 0 = a) (h1 : f 1 = b) :
    f = ![a, b] :=
  funext fun i => Fin.cases h0 (fun j => Fin.cases h1 (fun k => Fin.elim0 k) j) i

private theorem phiInf_realize {L : FirstOrder.Language.{u, v}} (M : Type w) [L.Structure M]
    [Nonempty M] :
    (phiInf L).Realize M ↔ Infinite M := by
  rw [phiInf, toPrenexSentence_realize]
  simp only [evB]
  have hR : ∀ (S : Set (Fin 2 → M)) (v : ℕ → M) (x y : ℕ),
      ((CtxProj.ofBHead.{0} [2] [] []).atom ⟨0, Nat.zero_lt_one⟩ ![x, y]).eval
        (flatBEnv [[2]] ((S, empEnv M), empEnv M) (empEnv M)) v ↔
        ![v x, v y] ∈ S := fun S v x y => by
    change (fun i => v (![x, y] _)) ∈ S ↔ ![v x, v y] ∈ S
    exact Iff.of_eq (congrArg (· ∈ S) (fin2_eq _ _ _ rfl rfl))
  have hmat : ∀ (S : Set (Fin 2 → M)) (v : ℕ → M),
      dedekindInfMat.eval
        (flatBEnv [[2]] ((S, empEnv M), empEnv M) (empEnv M)) v ↔
        (∀ a : M, ∃ b : M, ![a, b] ∈ S ∧ ∀ c : M, ![a, c] ∈ S → c = b) ∧
        (∀ a b c : M, ![a, c] ∈ S ∧ ![b, c] ∈ S → a = b) ∧
        (∃ b : M, ∀ a : M, ![a, b] ∉ S) := fun S v => by
    simp only [dedekindInfMat, NFO.eval_conj, NFO.eval, NFO.eval_ex, hR]
    refine and_congr (forall_congr' fun a => exists_congr fun b =>
        and_congr ?_ (forall_congr' fun c => ?_))
      (and_congr (forall_congr' fun a => forall_congr' fun b => forall_congr' fun c => ?_)
        (exists_congr fun b => forall_congr' fun a => ?_))
    · simp [Function.update]
    · simp [Function.update]
    · simp [Function.update]
    · exact not_congr ((hR S _ 0 1).trans (by simp [Function.update]))
  refine ⟨fun ⟨⟨S, _⟩, h⟩ => ?_, fun hinf => ?_⟩
  · obtain ⟨htot, hinj, b₀, hb₀⟩ := (hmat S (fun _ => Classical.arbitrary M)).1
      (h (Classical.arbitrary M))
    choose f hf _ using htot
    have hfinj : Function.Injective f := fun a₁ a₂ heq =>
      hinj a₁ a₂ (f a₁) ⟨hf a₁, heq ▸ hf a₂⟩
    have hg : Function.Injective (fun n : ℕ => (f^[n]) b₀) := by
      intro m n
      induction m generalizing n with
      | zero =>
        cases n with
        | zero => exact fun _ => rfl
        | succ n =>
          intro heq
          have heq' : b₀ = f ((f^[n]) b₀) := by
            simpa only [Function.iterate_zero_apply, Function.iterate_succ_apply'] using heq
          have hmem := hf ((f^[n]) b₀); rw [← heq'] at hmem; exact False.elim (hb₀ _ hmem)
      | succ m ih =>
        cases n with
        | zero =>
          intro heq
          have heq' : f ((f^[m]) b₀) = b₀ := by
            simpa only [Function.iterate_zero_apply, Function.iterate_succ_apply'] using heq
          have hmem := hf ((f^[m]) b₀); rw [heq'] at hmem; exact False.elim (hb₀ _ hmem)
        | succ n =>
          simp only [Function.iterate_succ', Function.comp_apply]
          exact fun heq => congrArg Nat.succ (ih (hfinj heq))
    exact Infinite.of_injective _ hg
  · let _ : Infinite M := hinf
    let emb : ℕ ↪ M := Infinite.natEmbedding M
    classical
    let f : M → M := fun a =>
      if h : ∃ k : ℕ, emb k = a then emb (h.choose + 1) else a
    have hfinj : Function.Injective f := fun a₁ a₂ heq => by
      simp only [f] at heq
      split_ifs at heq with h₁ h₂ h₂
      · have hk : h₁.choose = h₂.choose := Nat.succ.inj (emb.injective heq)
        rw [← h₁.choose_spec, ← h₂.choose_spec, hk]
      · exact False.elim (h₂ ⟨h₁.choose + 1, heq⟩)
      · exact False.elim (h₁ ⟨h₂.choose + 1, heq.symm⟩)
      · exact heq
    have hmiss : ∀ a : M, f a ≠ emb 0 := fun a heq => by
      simp only [f] at heq
      split_ifs at heq with h₁
      · exact Nat.succ_ne_zero h₁.choose (emb.injective heq)
      · exact h₁ ⟨0, heq.symm⟩
    let S : Set (Fin 2 → M) := {g | f (g 0) = g 1}
    refine ⟨(S, ⟨⟩), fun d => (hmat S (fun _ => d)).2 ?_⟩
    exact ⟨fun a => ⟨f a, rfl, fun _ hc => hc.symm⟩,
      fun _ _ _ ⟨ha, hb⟩ => hfinj (ha.trans hb.symm),
      ⟨emb 0, fun a ha => hmiss a ha⟩⟩

private def uncountableMat : NFO (bCtx [[1, 1, 2], [1, 2]] []) :=
  let p0 := (CtxProj.ofRHead.{0} [1, 1, 2] []).comp
    (CtxProj.ofRBase.{0} [1, 2] (revP [1, 1, 2] []))
  let p1 := CtxProj.ofRHead.{0} [1, 2] (revP [1, 1, 2] [])
  let Om (x : ℕ) := p0.atom ⟨0, Nat.zero_lt_succ 2⟩ ![x]
  let Zr (x : ℕ) := p0.atom ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ![x]
  let Sc (x y : ℕ) := p0.atom ⟨2, Nat.lt_succ_self 2⟩ ![x, y]
  let Xr (x : ℕ) := p1.atom ⟨0, Nat.zero_lt_succ 1⟩ ![x]
  let Fr (x y : ℕ) := p1.atom ⟨1, Nat.lt_succ_self 1⟩ ![x, y]
  let zUniq := NFO.ex 0 ((Zr 0).conj ((Om 0).conj (NFO.all 1 ((Zr 1).imp (.eq 1 0)))))
  let sTot := NFO.all 0 ((Om 0).imp
    (NFO.ex 1 ((Om 1).conj ((Sc 0 1).conj (NFO.all 2 ((Sc 0 2).imp (.eq 2 1)))))))
  let sNoZ := NFO.all 0 (NFO.all 1 (((Om 0).conj (Zr 1)).imp (Sc 0 1).neg))
  let sInj := NFO.all 0 (NFO.all 1 (NFO.all 2
    (((Om 0).conj ((Om 1).conj ((Sc 0 2).conj (Sc 1 2)))).imp (.eq 0 1))))
  let indHyp := (NFO.all 0 ((Zr 0).imp (Xr 0))).conj
    (NFO.all 0 (NFO.all 1 (((Om 0).conj ((Xr 0).conj (Sc 0 1))).imp (Xr 1))))
  let indAx := indHyp.imp (NFO.all 0 ((Om 0).imp (Xr 0)))
  let fTot := NFO.all 0 ((Om 0).imp (NFO.ex 1 ((Fr 0 1).conj (NFO.all 2 ((Fr 0 2).imp (.eq 2 1))))))
  let noSurj := fTot.imp (NFO.ex 1 (NFO.all 0 ((Om 0).imp (Fr 0 1).neg)))
  zUniq.conj (sTot.conj (sNoZ.conj (sInj.conj (indAx.conj noSurj))))

private def phiUncountable (L : FirstOrder.Language.{u, v}) : SOSentence L :=
  toPrenex L true [[1, 1, 2], [1, 2]] uncountableMat

private theorem phiUncountable_meta (L : FirstOrder.Language.{u, v}) :
    (phiUncountable L).IsSigma1 2 ∧
      (phiUncountable L).HasPosArities ∧
      (phiUncountable L).IsPureEquality :=
  toPrenexSentence_isSigma1 L [[1, 1, 2], [1, 2]]
    (by intro bs hbs r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs
        rcases hbs with rfl | rfl <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega))
    uncountableMat

private theorem phiUncountable_realize {L : FirstOrder.Language.{u, v}} (M : Type w)
    [L.Structure M] [Nonempty M] :
    (phiUncountable L).Realize M ↔ ¬ Countable M := by
  rw [phiUncountable, toPrenexSentence_realize]
  simp only [evB]
  have evalMat : ∀ (Om Zr : Set (Fin 1 → M)) (Sc : Set (Fin 2 → M))
      (Xr : Set (Fin 1 → M)) (Fr : Set (Fin 2 → M)) (d : M),
      uncountableMat.eval (flatBEnv [[1, 1, 2], [1, 2]]
        ((Om, (Zr, (Sc, ⟨⟩))), ((Xr, (Fr, ⟨⟩)), ⟨⟩)) (empEnv M))
        (fun _ => d) ↔
      (∃ z : M, ![z] ∈ Zr ∧ ![z] ∈ Om ∧ ∀ y : M, ![y] ∈ Zr → y = z) ∧
      (∀ a : M, ![a] ∈ Om → ∃ b : M, ![b] ∈ Om ∧ ![a, b] ∈ Sc ∧ ∀ c : M, ![a, c] ∈ Sc → c = b) ∧
      (∀ a b : M, ![a] ∈ Om ∧ ![b] ∈ Zr → ![a, b] ∉ Sc) ∧
      (∀ a b c : M, ![a] ∈ Om ∧ ![b] ∈ Om ∧ ![a, c] ∈ Sc ∧ ![b, c] ∈ Sc → a = b) ∧
      (((∀ a : M, ![a] ∈ Zr → ![a] ∈ Xr) ∧
          (∀ a b : M, ![a] ∈ Om ∧ ![a] ∈ Xr ∧ ![a, b] ∈ Sc → ![b] ∈ Xr)) →
        ∀ a : M, ![a] ∈ Om → ![a] ∈ Xr) ∧
      ((∀ a : M, ![a] ∈ Om → ∃ y : M, ![a, y] ∈ Fr ∧ ∀ c : M, ![a, c] ∈ Fr → c = y) →
        ∃ y : M, ∀ a : M, ![a] ∈ Om → ![a, y] ∉ Fr) := by
    intro Om Zr Sc Xr Fr d
    let B0 : RelEnv M [1, 1, 2] := (Om, (Zr, (Sc, ⟨⟩)))
    let B1 : RelEnv M [1, 2] := (Xr, (Fr, ⟨⟩))
    let E := flatBEnv [[1, 1, 2], [1, 2]] (B0, (B1, PUnit.unit)) (empEnv M)
    let aOm (x : ℕ) : NFO (bCtx [[1, 1, 2], [1, 2]] []) :=
      ((CtxProj.ofRHead.{0} [1, 1, 2] []).comp
        (CtxProj.ofRBase.{0} [1, 2] (revP [1, 1, 2] []))).atom ⟨0, Nat.zero_lt_succ 2⟩ ![x]
    let aZr (x : ℕ) : NFO (bCtx [[1, 1, 2], [1, 2]] []) :=
      ((CtxProj.ofRHead.{0} [1, 1, 2] []).comp
        (CtxProj.ofRBase.{0} [1, 2] (revP [1, 1, 2] []))).atom
          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ![x]
    let aSc (x y : ℕ) : NFO (bCtx [[1, 1, 2], [1, 2]] []) :=
      ((CtxProj.ofRHead.{0} [1, 1, 2] []).comp
        (CtxProj.ofRBase.{0} [1, 2] (revP [1, 1, 2] []))).atom ⟨2, Nat.lt_succ_self 2⟩ ![x, y]
    let aXr (x : ℕ) : NFO (bCtx [[1, 1, 2], [1, 2]] []) :=
      (CtxProj.ofRHead.{0} [1, 2] (revP [1, 1, 2] [])).atom ⟨0, Nat.zero_lt_succ 1⟩ ![x]
    let aFr (x y : ℕ) : NFO (bCtx [[1, 1, 2], [1, 2]] []) :=
      (CtxProj.ofRHead.{0} [1, 2] (revP [1, 1, 2] [])).atom ⟨1, Nat.lt_succ_self 1⟩ ![x, y]
    have hOm : ∀ v x, (aOm x).eval E v ↔ ![v x] ∈ Om :=
      fun _ _ => Iff.of_eq (congrArg (· ∈ Om) (fin1_eq _ _ rfl))
    have hZr : ∀ v x, (aZr x).eval E v ↔ ![v x] ∈ Zr :=
      fun _ _ => Iff.of_eq (congrArg (· ∈ Zr) (fin1_eq _ _ rfl))
    have hSc : ∀ v x y, (aSc x y).eval E v ↔ ![v x, v y] ∈ Sc :=
      fun _ _ _ => Iff.of_eq (congrArg (· ∈ Sc) (fin2_eq _ _ _ rfl rfl))
    have hXr : ∀ v x, (aXr x).eval E v ↔ ![v x] ∈ Xr :=
      fun _ _ => Iff.of_eq (congrArg (· ∈ Xr) (fin1_eq _ _ rfl))
    have hFr : ∀ v x y, (aFr x y).eval E v ↔ ![v x, v y] ∈ Fr :=
      fun _ _ _ => Iff.of_eq (congrArg (· ∈ Fr) (fin2_eq _ _ _ rfl rfl))
    have hmat : uncountableMat =
      (NFO.ex 0 ((aZr 0).conj ((aOm 0).conj (NFO.all 1 ((aZr 1).imp (.eq 1 0)))))).conj
      ((NFO.all 0 ((aOm 0).imp (NFO.ex 1 ((aOm 1).conj ((aSc 0 1).conj
        (NFO.all 2 ((aSc 0 2).imp (.eq 2 1)))))))).conj
      ((NFO.all 0 (NFO.all 1 (((aOm 0).conj (aZr 1)).imp (aSc 0 1).neg))).conj
      ((NFO.all 0 (NFO.all 1 (NFO.all 2
        (((aOm 0).conj ((aOm 1).conj ((aSc 0 2).conj (aSc 1 2)))).imp (.eq 0 1))))).conj
      ((((NFO.all 0 ((aZr 0).imp (aXr 0))).conj
        (NFO.all 0 (NFO.all 1 (((aOm 0).conj ((aXr 0).conj (aSc 0 1))).imp (aXr 1))))).imp
          (NFO.all 0 ((aOm 0).imp (aXr 0)))).conj
      ((NFO.all 0 ((aOm 0).imp (NFO.ex 1 ((aFr 0 1).conj
        (NFO.all 2 ((aFr 0 2).imp (.eq 2 1))))))).imp
          (NFO.ex 1 (NFO.all 0 ((aOm 0).imp (aFr 0 1).neg)))))))) := rfl
    change uncountableMat.eval E (fun _ => d) ↔ _
    rw [hmat]
    simp only [NFO.neg, NFO.eval_conj, NFO.eval_ex, NFO.eval, hOm, hZr, hSc, hXr, hFr,
      Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true, Nat.reduceEqDiff]
  refine ⟨fun ⟨⟨Om, ⟨Zr, ⟨Sc, _⟩⟩⟩, hall⟩ hcnt => ?_, fun hunc => ?_⟩
  · have _ : Countable M := hcnt
    have d0 : M := Classical.arbitrary M
    have hbase := (evalMat Om Zr Sc Set.univ ∅ d0).1 (hall (Set.univ, (∅, ⟨⟩)) d0)
    obtain ⟨⟨z₀, hz₀, hzOm, hzU⟩, hsTot, hsNoZ, hsInj, _, _⟩ := hbase
    classical
    let sFun : M → M := fun a =>
      if ha : ![a] ∈ Om then (hsTot a ha).choose else a
    have hsFun : ∀ a, ![a] ∈ Om → ![sFun a] ∈ Om ∧ ![a, sFun a] ∈ Sc := fun a ha => by
      simp only [sFun, dif_pos ha]
      exact ⟨(hsTot a ha).choose_spec.1, (hsTot a ha).choose_spec.2.1⟩
    let iota : ℕ → M := fun k => (sFun^[k]) z₀
    have hiotaOm : ∀ k, ![iota k] ∈ Om := fun k => by
      induction k with
      | zero => exact hzOm
      | succ k ih =>
        simp only [iota, Function.iterate_succ', Function.comp_apply]
        exact (hsFun _ ih).1
    have hiotaSc : ∀ k, ![iota k, iota (k + 1)] ∈ Sc := fun k => by
      simp only [iota, Function.iterate_succ', Function.comp_apply]
      exact (hsFun _ (hiotaOm k)).2
    have hiotaInj : Function.Injective iota := by
      intro m n
      induction m generalizing n with
      | zero =>
        cases n with
        | zero => exact fun _ => rfl
        | succ n =>
          exact fun (heq : z₀ = iota (n + 1)) => False.elim
            (hsNoZ (iota n) z₀ ⟨hiotaOm n, hz₀⟩ (heq.symm ▸ hiotaSc n))
      | succ m ih =>
        cases n with
        | zero =>
          exact fun (heq : iota (m + 1) = z₀) => False.elim
            (hsNoZ (iota m) z₀ ⟨hiotaOm m, hz₀⟩ (heq ▸ hiotaSc m))
        | succ n =>
          exact fun heq => congrArg Nat.succ
            (ih (hsInj (iota m) (iota n) (iota (m + 1))
              ⟨hiotaOm m, hiotaOm n, hiotaSc m, by rw [heq]; exact hiotaSc n⟩))
    have hOmSub : ∀ a, ![a] ∈ Om → ∃ k : ℕ, iota k = a := by
      let Xr : Set (Fin 1 → M) := {g | ∃ k : ℕ, iota k = g 0}
      have hind := ((evalMat Om Zr Sc Xr ∅ d0).1 (hall (Xr, (∅, ⟨⟩)) d0)).2.2.2.2.1
      intro a ha
      refine hind ⟨fun b hb => ⟨0, (hzU b hb).symm⟩, ?_⟩ a ha
      rintro b c ⟨hbOm, ⟨k, hk⟩, hbc⟩
      have hbk : b = iota k := hk.symm
      subst hbk
      have hc : c = iota (k + 1) := ((hsTot (iota k) hbOm).choose_spec.2.2 c hbc).trans
        (by simp only [iota, Function.iterate_succ', Function.comp_apply, sFun, dif_pos hbOm])
      exact ⟨k + 1, hc.symm⟩
    obtain ⟨g, hgsurj⟩ := exists_surjective_nat M
    let Fr : Set (Fin 2 → M) := {p | ∃ k : ℕ, p 0 = iota k ∧ p 1 = g k}
    have hno := ((evalMat Om Zr Sc Set.univ Fr d0).1
      (hall (Set.univ, (Fr, ⟨⟩)) d0)).2.2.2.2.2
    have hfTot : ∀ a, ![a] ∈ Om → ∃ y, ![a, y] ∈ Fr ∧ ∀ c, ![a, c] ∈ Fr → c = y := by
      intro a ha
      obtain ⟨k, rfl⟩ := hOmSub a ha
      refine ⟨g k, ⟨k, rfl, rfl⟩, fun c ⟨k', hk', hc⟩ => ?_⟩
      have hkk : k' = k := hiotaInj hk'.symm
      subst hkk
      exact hc
    obtain ⟨y, hy⟩ := hno hfTot
    obtain ⟨k, rfl⟩ := hgsurj y
    exact hy (iota k) (hiotaOm k) ⟨k, rfl, rfl⟩
  · have _ : Infinite M := not_finite_iff_infinite.1 fun _ => hunc inferInstance
    let emb : ℕ ↪ M := Infinite.natEmbedding M
    let Om : Set (Fin 1 → M) := {p | ∃ k : ℕ, emb k = p 0}
    let Zr : Set (Fin 1 → M) := {p | p 0 = emb 0}
    let Sc : Set (Fin 2 → M) := {p | ∃ k : ℕ, p 0 = emb k ∧ p 1 = emb (k + 1)}
    refine ⟨(Om, (Zr, (Sc, ⟨⟩))), fun ⟨Xr, ⟨Fr, _⟩⟩ d =>
      (evalMat Om Zr Sc Xr Fr d).2 ?_⟩
    refine ⟨⟨emb 0, rfl, ⟨0, rfl⟩, fun _ h => h⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro a ⟨k, rfl⟩
      refine ⟨emb (k + 1), ⟨k + 1, rfl⟩, ⟨k, rfl, rfl⟩, fun c ⟨k', hk', hc⟩ => ?_⟩
      cases emb.injective hk'
      exact hc
    · rintro a b ⟨_, hb⟩ ⟨k, _, h1⟩
      exact Nat.succ_ne_zero k (emb.injective (h1.symm.trans hb))
    · rintro a b c ⟨_, _, ⟨k₁, ha, hc₁⟩, ⟨k₂, hb, hc₂⟩⟩
      cases Nat.succ.inj (emb.injective (hc₁.symm.trans hc₂))
      exact ha.trans hb.symm
    · rintro ⟨h0, hs⟩ a ⟨k, rfl⟩
      induction k with
      | zero => exact h0 (emb 0) rfl
      | succ k ih => exact hs (emb k) (emb (k + 1)) ⟨⟨k, rfl⟩, ih, ⟨k, rfl, rfl⟩⟩
    · intro hfTot
      by_contra hno
      have hsurj : ∀ y : M, ∃ k : ℕ, ![emb k, y] ∈ Fr := fun y =>
        Classical.byContradiction fun hne =>
          hno ⟨y, fun a ⟨k, hk⟩ hfa => hne ⟨k, hk ▸ hfa⟩⟩
      let g : ℕ → M := fun k => (hfTot (emb k) ⟨k, rfl⟩).choose
      have hgsurj : Function.Surjective g := fun y => by
        obtain ⟨k, hk⟩ := hsurj y
        exact ⟨k, ((hfTot (emb k) ⟨k, rfl⟩).choose_spec.2 y hk).symm⟩
      exact hunc hgsurj.countable

private abbrev finLinearOrderStruct (i : ℕ) : BinaryRelLanguage.Structure (Fin (i + 1)) where
  funMap {_} f := PEmpty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 2, ⟨⟩ => xs 0 < xs 1

/-- Schweber's motivating `Π^1_1` well-ordering example: for the sequence `A i = Fin (i + 1)` of
finite strict linear orders in `BinaryRelLanguage`, the strict prenex positive-arity `Π^1_1`
well-ordering sentence is L-clopen on `βℕ \ ℕ` (where it is identically false) but not L-clopen on
`βℕ` (where its truth set is the set of principal ultrafilters). -/
theorem finiteLinearOrder_wellOrder_separation :
    ∃ (A : ℕ → Type) (_ : ∀ i, BinaryRelLanguage.Structure (A i)) (_ : ∀ i, Nonempty (A i))
      (ψ : SOSentence BinaryRelLanguage),
      ψ.IsPi1 1 ∧ ψ.HasPosArities ∧ IsLClopenNonprincipal A ψ ∧ ¬ IsLClopen A ψ := by
  let A : ℕ → Type := fun i => Fin (i + 1)
  let inst : ∀ i, BinaryRelLanguage.Structure (A i) := finLinearOrderStruct
  let ltF {ctx : List ℕ} {m : ℕ} (x y : Fin m) : SOFormula BinaryRelLanguage ctx m :=
    .rel (k := 2) ⟨⟩ ![.var x, .var y]
  let memX {m : ℕ} (x : Fin m) : SOFormula BinaryRelLanguage [1] m :=
    .relVar ⟨0, Nat.zero_lt_one⟩ ![.var x]
  let body : SOFormula BinaryRelLanguage [1] 0 :=
    .imp (SOFormula.exFO (memX 0))
      (SOFormula.exFO ((memX 0).conj (.allFO (.imp (memX 0) (ltF 0 1).neg))))
  have hbodyFO : body.IsFirstOrder := by
    simp only [body, SOFormula.exFO, SOFormula.conj, SOFormula.neg, memX, ltF,
      SOFormula.IsFirstOrder, and_self]
  have hbodyPos : body.HasPosArities := by
    simp only [body, SOFormula.exFO, SOFormula.conj, SOFormula.neg, memX, ltF,
      SOFormula.HasPosArities, and_self]
  let ψ : SOSentence BinaryRelLanguage := .allSO 1 body
  have hpi : ψ.IsPi1 1 := .allSO 1 (.base hbodyFO)
  have hpos : ψ.HasPosArities := ⟨Nat.zero_lt_one, hbodyPos⟩
  have hreal : ∀ (M : Type) [BinaryRelLanguage.Structure M],
      ψ.Realize M ↔ ∀ S : Set (Fin 1 → M), (∃ x : M, ![x] ∈ S) →
        ∃ y : M, ![y] ∈ S ∧ ∀ z : M, ![z] ∈ S →
          ¬ FirstOrder.Language.Structure.RelMap (L := BinaryRelLanguage) (n := 2)
              ⟨⟩ ![z, y] := by
    intro M _
    change (∀ S : Set (Fin 1 → M),
      SOFormula.Realize M (SOFormula.exFO (memX 0)) (show RelEnv M [1] from (S,
        PUnit.unit)) Fin.elim0 →
      SOFormula.Realize M (SOFormula.exFO ((memX 0).conj (.allFO (.imp (memX 0) (ltF 0 1).neg))))
        (show RelEnv M [1] from (S, PUnit.unit)) Fin.elim0) ↔ _
    refine forall_congr' fun S => imp_congr ?_ ?_
    · refine (exFO_realize _ _ _).trans (exists_congr fun x => ?_)
      exact Iff.of_eq (congrArg (· ∈ S) (fin1_eq x _ rfl))
    · refine (exFO_realize _ _ _).trans (exists_congr fun y => ?_)
      refine (conj_realize _ _ _ _).trans (and_congr ?_ (forall_congr' fun z => imp_congr ?_ ?_))
      · exact Iff.of_eq (congrArg (· ∈ S) (fin1_eq y _ rfl))
      · exact Iff.of_eq (congrArg (· ∈ S) (fin1_eq z _ rfl))
      · exact not_congr (Iff.of_eq (congrArg
          (FirstOrder.Language.Structure.RelMap (L := BinaryRelLanguage) (n := 2) PUnit.unit)
          (fin2_eq z y _ rfl rfl)))
  have hprinc : ∀ i : ℕ, ψ.Realize (A i) := fun i => by
    rw [hreal (A i)]
    intro S ⟨x, hx⟩
    classical
    let T : Finset (Fin (i + 1)) := Finset.univ.filter fun a => ![a] ∈ S
    have hTne : T.Nonempty := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩⟩
    refine ⟨T.min' hTne, (Finset.mem_filter.1 (T.min'_mem hTne)).2, fun z hz hlt => ?_⟩
    exact not_le_of_gt hlt (T.min'_le z (Finset.mem_filter.2 ⟨Finset.mem_univ z, hz⟩))
  have hnonp : ∀ u : NonprincipalUltrafilter, ¬ ψ.Realize ((u.1 : Filter ℕ).Product A) := by
    intro u hψ
    rw [hreal] at hψ
    let seq : ℕ → ∀ i, A i := fun n i =>
      if h : n < i + 1 then ⟨i - n, Nat.lt_succ_of_le (Nat.sub_le i n)⟩
      else ⟨0, Nat.zero_lt_succ i⟩
    have hdesc : ∀ n : ℕ,
        FirstOrder.Language.Structure.RelMap (L := BinaryRelLanguage) (n := 2) PUnit.unit
          ![(seq (n + 1) : (u.1 : Filter ℕ).Product A),
            (seq n : (u.1 : Filter ℕ).Product A)] := fun n => by
      have hcof : {i : ℕ | n + 1 < i + 1} ∈ u.1 :=
        (ultrafilter_nonp_iff u.1).1 u.2
          (Filter.mem_cofinite.2 ((Set.finite_le_nat n).subset fun i hi => by
            have hi' : ¬ n + 1 < i + 1 := hi
            exact Nat.le_of_not_lt fun hlt => hi' (Nat.succ_lt_succ hlt)))
      refine Filter.mem_of_superset hcof fun i (hi : n + 1 < i + 1) => ?_
      change (seq (n + 1) i).1 < (seq n i).1
      have hi0 : n < i + 1 := lt_trans (Nat.lt_succ_self n) hi
      simp only [seq, dif_pos hi, dif_pos hi0]
      exact Nat.sub_lt_sub_left (Nat.lt_of_succ_lt_succ hi) (Nat.lt_succ_self n)
    let S : Set (Fin 1 → (u.1 : Filter ℕ).Product A) :=
      {p | ∃ n : ℕ, p 0 = (seq n : (u.1 : Filter ℕ).Product A)}
    obtain ⟨y, ⟨n, hy⟩, hmin⟩ := hψ S ⟨(seq 0 : (u.1 : Filter ℕ).Product A), 0, rfl⟩
    subst hy
    exact hmin (seq (n + 1) : (u.1 : Filter ℕ).Product A) ⟨n + 1, rfl⟩ (hdesc n)
  refine ⟨A, inst, fun i => ⟨0⟩, ψ, hpi, hpos, ?_, ?_⟩
  · exact isLClopenNonprincipal_of_const A (P := False) fun u =>
      ⟨fun h => hnonp u h, False.elim⟩
  · intro hcl
    have heq : (UltraproductTruthSet A ψ)ᶜ = {u : Ultrafilter ℕ | ∀ i : ℕ, u ≠ pure i} := by
      ext u
      refine ⟨fun (hnu : ¬ ψ.Realize _) i hi => ?_, fun hnp => hnonp ⟨u, hnp⟩⟩
      subst hi
      exact hnu ((sent_realize_eqv (upPureEqv A i) ψ).1 (hprinc i))
    exact nonprincipal_set_not_isClopen (heq ▸ hcl.compl)

/-! ## Section 7: Pointed-Trivial Structures and Language-Uniform Reduction -/

private abbrev emptyStruct (M : Type w) : FirstOrder.Language.empty.Structure M where
  funMap f := Empty.elim f
  RelMap r := Empty.elim r

private abbrev ptStruct (L : FirstOrder.Language.{u, v}) (M : Type w) (m₀ : M) :
    L.Structure M where
  funMap _ _ := m₀
  RelMap _ _ := False

private noncomputable def ptEqv (L : FirstOrder.Language.{u, v})
    {M N : Type w} (m₀ : M) (n₀ : N) (e : M ≃ N) :
    @FirstOrder.Language.Equiv L M N (ptStruct L M m₀) (ptStruct L N n₀) := by
  let _ : L.Structure M := ptStruct L M m₀
  let _ : L.Structure N := ptStruct L N n₀
  classical
  let e' : M ≃ N := e.trans (Equiv.swap (e m₀) n₀)
  refine
    { toEquiv := e'
      map_fun' := fun _ _ => ?_
      map_rel' := fun _ _ => Iff.rfl }
  change e' m₀ = n₀
  exact Equiv.swap_apply_left (e m₀) n₀

private noncomputable def upPtEqv (L : FirstOrder.Language.{u, v})
    (A : ℕ → Type w) (a₀ : ∀ i, A i) (u : Ultrafilter ℕ) {N : Type w} (n₀ : N)
    (e : @Filter.Product ℕ (u : Filter ℕ) A ≃ N) :
    @FirstOrder.Language.Equiv L ((u : Filter ℕ).Product A) N
      (let _ : ∀ i, L.Structure (A i) := fun i => ptStruct L (A i) (a₀ i)
       inferInstance)
      (ptStruct L N n₀) := by
  let _ : ∀ i, L.Structure (A i) := fun i => ptStruct L (A i) (a₀ i)
  let _ : L.Structure N := ptStruct L N n₀
  let p₀ : (u : Filter ℕ).Product A := (a₀ : (u : Filter ℕ).Product A)
  classical
  let e' : (u : Filter ℕ).Product A ≃ N := e.trans (Equiv.swap (e p₀) n₀)
  refine
    { toEquiv := e'
      map_fun' := fun f xs => ?_
      map_rel' := fun R xs => ?_ }
  · have hq : ∀ k, ∃ g : ∀ i, A i, xs k = (g : (u : Filter ℕ).Product A) :=
      fun k => Quotient.inductionOn (xs k) fun g => ⟨g, rfl⟩
    choose g hg using hq
    have hxs : xs = fun k => (g k : (u : Filter ℕ).Product A) := funext hg
    rw [hxs]
    have hfc : @FirstOrder.Language.Structure.funMap L ((u : Filter ℕ).Product A) _ _ f
        (fun k => (g k : (u : Filter ℕ).Product A)) = p₀ :=
      FirstOrder.Language.Ultraproduct.funMap_cast f g
    rw [hfc]
    exact Equiv.swap_apply_left (e p₀) n₀
  · have hq : ∀ k, ∃ g : ∀ i, A i, xs k = (g : (u : Filter ℕ).Product A) :=
      fun k => Quotient.inductionOn (xs k) fun g => ⟨g, rfl⟩
    choose g hg using hq
    have hxs : xs = fun k => (g k : (u : Filter ℕ).Product A) := funext hg
    rw [hxs]
    refine ⟨fun h => False.elim h, fun h => ?_⟩
    have _ : ∀ j, Nonempty (A j) := fun j => ⟨a₀ j⟩
    have hr := (FirstOrder.Language.Ultraproduct.realize_formula_cast
      (FirstOrder.Language.Relations.formula R FirstOrder.Language.Term.var) g).1 h
    obtain ⟨_, hi⟩ := Filter.nonempty_of_mem hr
    exact hi

private def elimTrivTerm {L : FirstOrder.Language.{u, v}} {m : ℕ} :
    L.Term (Fin m) → FirstOrder.Language.empty.Term (Fin (m + 1))
  | .var i => .var i.castSucc
  | .func _ _ => .var (Fin.last m)

private theorem elimTrivTerm_realize {L : FirstOrder.Language.{u, v}} {M : Type w} (m₀ : M)
    {m : ℕ} (v : Fin m → M) (t : L.Term (Fin m)) :
    @FirstOrder.Language.Term.realize FirstOrder.Language.empty M (emptyStruct M) _
      (Fin.snoc v m₀) (elimTrivTerm t) =
      @FirstOrder.Language.Term.realize L M (ptStruct L M m₀) _ v t := by
  cases t with
  | var i => exact Fin.snoc_castSucc (α := fun _ => M) m₀ v i
  | func _ _ => exact Fin.snoc_last (α := fun _ => M) m₀ v

private def elimPointedTriv {L : FirstOrder.Language.{u, v}} :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m →
      SOFormula FirstOrder.Language.empty ctx (m + 1)
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal (elimTrivTerm t₁) (elimTrivTerm t₂)
  | _, _, .rel _ _ => .falsum
  | _, _, .relVar j ts => .relVar j (fun i => elimTrivTerm (ts i))
  | _, _, .imp φ ψ => .imp (elimPointedTriv φ) (elimPointedTriv ψ)
  | _, _, .allFO φ => .allFO (elimPointedTriv φ)
  | _, _, .allSO r φ => .allSO r (elimPointedTriv φ)
  | _, _, .exSO r φ => .exSO r (elimPointedTriv φ)

private theorem elimPointedTriv_isFirstOrder {L : FirstOrder.Language.{u, v}} :
    ∀ {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx m),
      φ.IsFirstOrder → (elimPointedTriv φ).IsFirstOrder
  | _, _, .falsum, _ => trivial
  | _, _, .equal _ _, _ => trivial
  | _, _, .rel _ _, _ => trivial
  | _, _, .relVar _ _, _ => trivial
  | _, _, .imp φ ψ, h =>
    ⟨elimPointedTriv_isFirstOrder φ h.1, elimPointedTriv_isFirstOrder ψ h.2⟩
  | _, _, .allFO φ, h => elimPointedTriv_isFirstOrder φ h
  | _, _, .allSO _ _, h => False.elim h
  | _, _, .exSO _ _, h => False.elim h

private theorem elimPointedTriv_genHierarchy {L : FirstOrder.Language.{u, v}} :
    ∀ (n : ℕ) {b : Bool} {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx m),
      φ.IsGenHierarchy n b → (elimPointedTriv φ).IsGenHierarchy n b
  | 0, _, _, _, φ, h => elimPointedTriv_isFirstOrder φ h
  | n + 1, _, _, _, _, h => by
    induction h with
    | base hp => exact .base (elimPointedTriv_genHierarchy n _ hp)
    | falsum => exact .falsum
    | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
    | allFO _ ih => exact .allFO ih
    | exSO r _ ih => exact .exSO r ih
    | allSO r _ ih => exact .allSO r ih

private theorem elimPointedTriv_realize {L : FirstOrder.Language.{u, v}} {M : Type w} (m₀ : M) :
    ∀ {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx m) (env : RelEnv M ctx) (v : Fin m → M),
      @SOFormula.Realize FirstOrder.Language.empty M (emptyStruct M) _ _
        (elimPointedTriv φ) env (Fin.snoc v m₀) ↔
        @SOFormula.Realize L M (ptStruct L M m₀) _ _ φ env v
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .equal t₁ t₂, _, v => by
    let _ : FirstOrder.Language.empty.Structure M := emptyStruct M
    let _ : L.Structure M := ptStruct L M m₀
    simp only [elimPointedTriv, SOFormula.Realize, elimTrivTerm_realize]
  | _, _, .rel _ _, _, _ => Iff.rfl
  | _, _, .relVar _ ts, env, v => by
    let _ : FirstOrder.Language.empty.Structure M := emptyStruct M
    let _ : L.Structure M := ptStruct L M m₀
    simp only [elimPointedTriv, SOFormula.Realize, elimTrivTerm_realize]
  | _, _, .imp φ ψ, env, v =>
    imp_congr (elimPointedTriv_realize m₀ φ env v) (elimPointedTriv_realize m₀ ψ env v)
  | _, _, .allFO φ, env, v =>
    forall_congr' fun x => by
      have hcs : (Fin.cons x (Fin.snoc v m₀) : Fin (_ + 2) → M) =
          (Fin.snoc (Fin.cons x v) m₀ : Fin (_ + 2) → M) := funext fun i =>
        Fin.cases ((Fin.snoc_castSucc (α := fun _ => M) m₀ (Fin.cons x v) 0).symm)
          (fun j => Fin.lastCases (by
              change Fin.snoc (α := fun _ => M) v m₀ (Fin.last _) =
                Fin.snoc (α := fun _ => M) (Fin.cons x v) m₀ (Fin.last _).succ
              rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last])
            (fun k => by
              change Fin.snoc (α := fun _ => M) v m₀ k.castSucc =
                Fin.snoc (α := fun _ => M) (Fin.cons x v) m₀ k.castSucc.succ
              rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl) j) i
      rw [hcs]
      exact elimPointedTriv_realize m₀ φ env (Fin.cons x v)
  | _, _, .allSO _ φ, env, v =>
    forall_congr' fun S => elimPointedTriv_realize m₀ φ (S, env) v
  | _, _, .exSO _ φ, env, v =>
    exists_congr fun S => elimPointedTriv_realize m₀ φ (S, env) v

private def shiftRelCtx1 {L : FirstOrder.Language.{u, v}} (r₀ : ℕ) :
    {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → SOFormula L (ctx ++ [r₀]) m
  | _, _, .falsum => .falsum
  | _, _, .equal t₁ t₂ => .equal t₁ t₂
  | _, _, .rel R ts => .rel R ts
  | ctx, _, .relVar j ts =>
      have hj : j.1 < (ctx ++ [r₀]).length := by
        rw [List.length_append]; exact lt_of_lt_of_le j.2 (Nat.le_add_right _ _)
      have heq : (ctx ++ [r₀]).get ⟨j.1, hj⟩ = ctx.get j :=
        List.getElem_append_left j.2
      .relVar ⟨j.1, hj⟩ (fun i => ts (Fin.cast heq i))
  | _, _, .imp φ ψ => .imp (shiftRelCtx1 r₀ φ) (shiftRelCtx1 r₀ ψ)
  | _, _, .allFO φ => .allFO (shiftRelCtx1 r₀ φ)
  | _, _, .allSO r φ => .allSO r (shiftRelCtx1 r₀ φ)
  | _, _, .exSO r φ => .exSO r (shiftRelCtx1 r₀ φ)

private def snocRelEnv {M : Type w} {r₀ : ℕ} (S₀ : Set (Fin r₀ → M)) :
    {ctx : List ℕ} → RelEnv M ctx → RelEnv M (ctx ++ [r₀])
  | [], _ => (S₀, ⟨⟩)
  | _ :: _, (S, env) => (S, snocRelEnv S₀ env)

private theorem snocRelEnv_get {M : Type w} {r₀ : ℕ} (S₀ : Set (Fin r₀ → M)) :
    ∀ {ctx : List ℕ} (env : RelEnv M ctx) (j : Fin ctx.length)
      (hj : j.1 < (ctx ++ [r₀]).length)
      (heq : (ctx ++ [r₀]).get ⟨j.1, hj⟩ = ctx.get j)
      (g : Fin ((ctx ++ [r₀]).get ⟨j.1, hj⟩) → M),
      g ∈ (snocRelEnv S₀ env).get ⟨j.1, hj⟩ ↔
        (fun i => g (Fin.cast heq.symm i)) ∈ env.get j
  | _ :: _, (_, _), ⟨0, _⟩, _, _, _ => Iff.rfl
  | _ :: _, (_, env), ⟨j + 1, h⟩, hj, heq, g =>
    snocRelEnv_get S₀ env ⟨j, Nat.lt_of_succ_lt_succ h⟩
      (Nat.lt_of_succ_lt_succ hj) heq g

private theorem shiftRelCtx1_realize {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] (r₀ : ℕ) (S₀ : Set (Fin r₀ → M)) :
    ∀ {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx m) (env : RelEnv M ctx) (v : Fin m → M),
      (shiftRelCtx1 r₀ φ).Realize M (snocRelEnv S₀ env) v ↔ φ.Realize M env v
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .equal _ _, _, _ => Iff.rfl
  | _, _, .rel _ _, _, _ => Iff.rfl
  | _, _, .relVar j _, env, _ => snocRelEnv_get S₀ env j _ (List.getElem_append_left j.2) _
  | _, _, .imp φ ψ, env, v =>
    imp_congr (shiftRelCtx1_realize r₀ S₀ φ env v) (shiftRelCtx1_realize r₀ S₀ ψ env v)
  | _, _, .allFO φ, env, v =>
    forall_congr' fun x => shiftRelCtx1_realize r₀ S₀ φ env (Fin.cons x v)
  | _, _, .allSO _ φ, env, v =>
    forall_congr' fun S => shiftRelCtx1_realize r₀ S₀ φ (S, env) v
  | _, _, .exSO _ φ, env, v =>
    exists_congr fun S => shiftRelCtx1_realize r₀ S₀ φ (S, env) v

private theorem shiftRelCtx1_isFirstOrder {L : FirstOrder.Language.{u, v}} (r₀ : ℕ) :
    ∀ {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx m),
      φ.IsFirstOrder → (shiftRelCtx1 r₀ φ).IsFirstOrder
  | _, _, .falsum, _ => trivial
  | _, _, .equal _ _, _ => trivial
  | _, _, .rel _ _, _ => trivial
  | _, _, .relVar _ _, _ => trivial
  | _, _, .imp φ ψ, h =>
    ⟨shiftRelCtx1_isFirstOrder r₀ φ h.1, shiftRelCtx1_isFirstOrder r₀ ψ h.2⟩
  | _, _, .allFO φ, h => shiftRelCtx1_isFirstOrder r₀ φ h
  | _, _, .allSO _ _, h => False.elim h
  | _, _, .exSO _ _, h => False.elim h

private theorem shiftRelCtx1_genHierarchy {L : FirstOrder.Language.{u, v}} (r₀ : ℕ) :
    ∀ (n : ℕ) {b : Bool} {ctx : List ℕ} {m : ℕ} (φ : SOFormula L ctx m),
      φ.IsGenHierarchy n b → (shiftRelCtx1 r₀ φ).IsGenHierarchy n b
  | 0, _, _, _, φ, h => shiftRelCtx1_isFirstOrder r₀ φ h
  | n + 1, _, _, _, _, h => by
    induction h with
    | base hp => exact .base (shiftRelCtx1_genHierarchy r₀ n _ hp)
    | falsum => exact .falsum
    | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
    | allFO _ ih => exact .allFO ih
    | exSO r _ ih => exact .exSO r ih
    | allSO r _ ih => exact .allSO r ih

private theorem isFirstOrder_genHierarchy :
    ∀ (n : ℕ) (b : Bool) {L : FirstOrder.Language.{u, v}} {ctx : List ℕ} {m : ℕ}
      {φ : SOFormula L ctx m}, φ.IsFirstOrder → φ.IsGenHierarchy n b
  | 0, _, _, _, _, _, h => h
  | n + 1, b, _, _, _, _, h => .base (isFirstOrder_genHierarchy n (!b) h)

private def closePointedTriv {L : FirstOrder.Language.{u, v}} (φ : SOSentence L) :
    SOSentence FirstOrder.Language.empty :=
  let Z0 : SOFormula FirstOrder.Language.empty [1] 1 :=
    .relVar ⟨0, Nat.zero_lt_one⟩ ![.var 0]
  let Z1 : SOFormula FirstOrder.Language.empty [1] 2 :=
    .relVar ⟨0, Nat.zero_lt_one⟩ ![.var 1]
  let Z02 : SOFormula FirstOrder.Language.empty [1] 2 :=
    .relVar ⟨0, Nat.zero_lt_one⟩ ![.var 0]
  let exZ : SOFormula FirstOrder.Language.empty [1] 0 :=
    SOFormula.exFO (Z0.conj (.allFO (.imp Z02 (.equal (.var 0) (.var 1)))))
  let body : SOFormula FirstOrder.Language.empty [1] 0 :=
    .allFO (.imp Z0 (shiftRelCtx1 1 (elimPointedTriv φ)))
  let _ := Z1
  .exSO 1 (exZ.conj body)

private theorem closePointedTriv_isGenSigma1 {L : FirstOrder.Language.{u, v}} {n : ℕ}
    (hn : 1 ≤ n) {φ : SOSentence L} (hφ : φ.IsGenSigma1 n) :
    (closePointedTriv φ).IsGenSigma1 n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hsh : (shiftRelCtx1 1 (elimPointedTriv φ)).IsGenHierarchy (k + 1) true :=
    shiftRelCtx1_genHierarchy 1 (k + 1) _ (elimPointedTriv_genHierarchy (k + 1) φ hφ)
  have hz : (SOFormula.relVar (ctx :=
    [1]) ⟨0, Nat.zero_lt_one⟩ ![.var 0] : SOFormula FirstOrder.Language.empty [1] 1).IsGenHierarchy
      (k + 1) false :=
    isFirstOrder_genHierarchy (k + 1) false trivial
  have hbody : (SOFormula.allFO (.imp (.relVar (ctx := [1]) ⟨0, Nat.zero_lt_one⟩ ![.var 0])
      (shiftRelCtx1 1 (elimPointedTriv φ)))).IsGenHierarchy (k + 1) true :=
    .allFO (.imp hz hsh)
  have hexZ_fo : (SOFormula.exFO ((SOFormula.relVar (ctx :=
    [1]) ⟨0, Nat.zero_lt_one⟩ ![.var 0]).conj
      (.allFO (.imp (.relVar (ctx :=
        [1]) ⟨0, Nat.zero_lt_one⟩ ![.var 0]) (.equal (.var 0) (.var 1))))) :
      SOFormula FirstOrder.Language.empty [1] 0).IsFirstOrder :=
    by simp [SOFormula.exFO, SOFormula.conj, SOFormula.neg, SOFormula.IsFirstOrder]
  have hexZ : _ := isFirstOrder_genHierarchy (k + 1) true hexZ_fo
  have hconj : ∀ {a b : SOFormula FirstOrder.Language.empty [1] 0},
      a.IsGenHierarchy (k + 1) true → b.IsGenHierarchy (k + 1) true →
        (a.conj b).IsGenHierarchy (k + 1) true := fun ha hb =>
    .imp (.imp ha (.imp hb .falsum)) .falsum
  exact .exSO 1 (hconj hexZ hbody)

private theorem closePointedTriv_realize {L : FirstOrder.Language.{u, v}} {M : Type w} (m₀ : M)
    (φ : SOSentence L) :
    @SOSentence.Realize FirstOrder.Language.empty M (emptyStruct M) (closePointedTriv φ) ↔
      @SOSentence.Realize L M (ptStruct L M m₀) φ := by
  let _ : FirstOrder.Language.empty.Structure M := emptyStruct M
  have hsnoc : ∀ x : M, @Fin.cons 0 (fun _ => M) x Fin.elim0 =
      @Fin.snoc 0 (fun _ => M) Fin.elim0 x :=
    fun _ => funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
  refine ⟨fun ⟨S, hS⟩ => ?_, fun hφ => ?_⟩
  · obtain ⟨hex, hbody⟩ := (conj_realize (ctx := [1]) _ _ (S, PUnit.unit) Fin.elim0).1 hS
    obtain ⟨z, hz⟩ := (exFO_realize (ctx := [1]) _ (S, PUnit.unit) Fin.elim0).1 hex
    obtain ⟨hzS, _⟩ := (conj_realize (ctx := [1]) _ _ (S, PUnit.unit) (Fin.cons z Fin.elim0)).1 hz
    have hbodyz := hbody z hzS
    have hsh := (shiftRelCtx1_realize 1 S (elimPointedTriv φ) ⟨⟩
      (Fin.cons z Fin.elim0)).1 hbodyz
    rw [hsnoc z] at hsh
    have hrealz : @SOSentence.Realize L M (ptStruct L M z) φ :=
      (elimPointedTriv_realize z φ (empEnv M) Fin.elim0).1 hsh
    exact (@sent_realize_eqv L M M (ptStruct L M z)
      (ptStruct L M m₀)
      (ptEqv L z m₀ (Equiv.refl M)) φ).2 hrealz
  · let S : Set (Fin 1 → M) := fun g => g 0 = m₀
    refine ⟨S, (conj_realize (ctx := [1]) _ _ (S, PUnit.unit) Fin.elim0).2 ⟨?_, ?_⟩⟩
    · refine (exFO_realize (ctx := [1]) _ (S, PUnit.unit) Fin.elim0).2 ⟨m₀, ?_⟩
      exact (conj_realize (ctx := [1]) _ _ (S, PUnit.unit) (Fin.cons m₀ Fin.elim0)).2
        ⟨rfl, fun y hy => hy⟩
    · intro x (hx : x = m₀)
      rw [hx]
      refine (shiftRelCtx1_realize 1 S (elimPointedTriv φ) (empEnv M)
        (Fin.cons m₀ Fin.elim0)).2 ?_
      rw [hsnoc m₀]
      exact (elimPointedTriv_realize m₀ φ (empEnv M) Fin.elim0).2 hφ

private theorem ptBoolTransfer (L : FirstOrder.Language.{u, v}) {n : ℕ}
    (hn : 1 ≤ n) {M N : Type} (m₀ : M) (n₀ : N)
    (heq : ∀ ψ : SOSentence FirstOrder.Language.empty, ψ.IsGenSigma1 n →
      (@SOSentence.Realize FirstOrder.Language.empty M (emptyStruct M) ψ ↔
        @SOSentence.Realize FirstOrder.Language.empty N (emptyStruct N) ψ)) :
    ∀ {φ : SOSentence L}, IsBoolGenSigma1 n φ →
      (@SOSentence.Realize L M (ptStruct L M m₀) φ ↔
        @SOSentence.Realize L N (ptStruct L N n₀) φ)
  | φ, .of_gen h =>
    (closePointedTriv_realize m₀ φ).symm.trans
      ((heq (closePointedTriv φ) (closePointedTriv_isGenSigma1 hn h)).trans
        (closePointedTriv_realize n₀ φ))
  | _, .falsum => Iff.rfl
  | _, .imp h₁ h₂ =>
    imp_congr (ptBoolTransfer L hn m₀ n₀ heq h₁)
      (ptBoolTransfer L hn m₀ n₀ heq h₂)

/-! ## Section 8: Monadic-over-Pairing Normal Form and Internal Tarski Table -/

private inductive PForm (k : ℕ) : Type
  | eq : ℕ → ℕ → PForm k
  | mem : Fin k → ℕ → PForm k
  | pair : ℕ → ℕ → ℕ → PForm k
  | neg : PForm k → PForm k
  | conj : PForm k → PForm k → PForm k
  | ex : ℕ → PForm k → PForm k

private def PForm.falsum {k : ℕ} : PForm k := .conj (.eq 0 0) (.neg (.eq 0 0))
private def PForm.disj {k : ℕ} (p q : PForm k) : PForm k := .neg (.conj p.neg q.neg)
private def PForm.imp {k : ℕ} (p q : PForm k) : PForm k := .neg (.conj p q.neg)
private def PForm.all {k : ℕ} (x : ℕ) (p : PForm k) : PForm k := .neg (.ex x p.neg)

private def PForm.eval {k : ℕ} {M : Type} (pi : M → M → M) (U : Fin k → Set M) :
    PForm k → (ℕ → M) → Prop
  | .eq x y, v => v x = v y
  | .mem t x, v => v x ∈ U t
  | .pair x y z, v => pi (v x) (v y) = v z
  | .neg p, v => ¬ p.eval pi U v
  | .conj p q, v => p.eval pi U v ∧ q.eval pi U v
  | .ex x p, v => ∃ a : M, p.eval pi U (Function.update v x a)

private theorem PForm.eval_falsum {k : ℕ} {M : Type} (pi : M → M → M) (U : Fin k → Set M)
    (v : ℕ → M) : (PForm.falsum : PForm k).eval pi U v ↔ False :=
  ⟨fun ⟨h, hn⟩ => hn h, False.elim⟩

private theorem PForm.eval_disj {k : ℕ} {M : Type} (pi : M → M → M) (U : Fin k → Set M)
    (p q : PForm k) (v : ℕ → M) :
    (p.disj q).eval pi U v ↔ p.eval pi U v ∨ q.eval pi U v := by
  simp only [PForm.disj, PForm.eval]
  exact ⟨fun h => Classical.byContradiction fun h' =>
      h ⟨fun hp => h' (Or.inl hp), fun hq => h' (Or.inr hq)⟩,
    fun h ⟨hnp, hnq⟩ => h.elim hnp hnq⟩

private theorem PForm.eval_imp {k : ℕ} {M : Type} (pi : M → M → M) (U : Fin k → Set M)
    (p q : PForm k) (v : ℕ → M) :
    (p.imp q).eval pi U v ↔ (p.eval pi U v → q.eval pi U v) := by
  simp only [PForm.imp, PForm.eval]
  exact ⟨fun h hp => Classical.byContradiction fun hnq => h ⟨hp, hnq⟩,
    fun h ⟨hp, hnq⟩ => hnq (h hp)⟩

private theorem PForm.eval_all {k : ℕ} {M : Type} (pi : M → M → M) (U : Fin k → Set M)
    (x : ℕ) (p : PForm k) (v : ℕ → M) :
    (p.all x).eval pi U v ↔ ∀ a : M, p.eval pi U (Function.update v x a) := by
  simp only [PForm.all, PForm.eval]
  exact ⟨fun h a => Classical.byContradiction fun hna => h ⟨a, hna⟩,
    fun h ⟨a, hna⟩ => hna (h a)⟩

private def PForm.varBound {k : ℕ} : PForm k → ℕ
  | .eq x y => max x y + 1
  | .mem _ x => x + 1
  | .pair x y z => max x (max y z) + 1
  | .neg p => p.varBound
  | .conj p q => max p.varBound q.varBound
  | .ex x p => max (x + 1) p.varBound

private theorem PForm.eval_congr_below {k : ℕ} {M : Type} (pi : M → M → M)
    (U : Fin k → Set M) :
    ∀ (p : PForm k) {v₁ v₂ : ℕ → M},
      (∀ x < p.varBound, v₁ x = v₂ x) → (p.eval pi U v₁ ↔ p.eval pi U v₂)
  | .eq x y, _, _, h => by
    simp only [PForm.eval, h x (by simp only [PForm.varBound]; omega),
      h y (by simp only [PForm.varBound]; omega)]
  | .mem _ x, _, _, h => by
    simp only [PForm.eval, h x (by simp only [PForm.varBound]; omega)]
  | .pair x y z, _, _, h => by
    simp only [PForm.eval, h x (by simp only [PForm.varBound]; omega),
      h y (by simp only [PForm.varBound]; omega), h z (by simp only [PForm.varBound]; omega)]
  | .neg p, _, _, h => not_congr (PForm.eval_congr_below pi U p h)
  | .conj p q, _, _, h =>
    and_congr
      (PForm.eval_congr_below pi U p fun x hx =>
        h x (lt_of_lt_of_le hx (Nat.le_max_left _ _)))
      (PForm.eval_congr_below pi U q fun x hx =>
        h x (lt_of_lt_of_le hx (Nat.le_max_right _ _)))
  | .ex x p, v₁, v₂, h =>
    exists_congr fun a => PForm.eval_congr_below pi U p fun y hy => by
      by_cases hyx : y = x
      · subst hyx; simp only [Function.update_self]
      · simp only [Function.update_of_ne hyx]
        exact h y (lt_of_lt_of_le hy (Nat.le_max_right _ _))

private def PForm.FreeBelow {k : ℕ} (m : ℕ) (p : PForm k) : Prop :=
  ∀ (M : Type) (pi : M → M → M) (U : Fin k → Set M) (v₁ v₂ : ℕ → M),
    (∀ x < m, v₁ x = v₂ x) → (p.eval pi U v₁ ↔ p.eval pi U v₂)

private def PForm.mapMem {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) : PForm k₁ → PForm k₂
  | .eq x y => .eq x y
  | .mem t x => .mem (f t) x
  | .pair x y z => .pair x y z
  | .neg p => .neg (p.mapMem f)
  | .conj p q => .conj (p.mapMem f) (q.mapMem f)
  | .ex x p => .ex x (p.mapMem f)

private theorem PForm.eval_mapMem {k₁ k₂ : ℕ} {M : Type} (pi : M → M → M)
    (f : Fin k₁ → Fin k₂) (U : Fin k₂ → Set M) :
    ∀ (p : PForm k₁) (v : ℕ → M), (p.mapMem f).eval pi U v ↔ p.eval pi (U ∘ f) v
  | .eq _ _, _ => Iff.rfl
  | .mem _ _, _ => Iff.rfl
  | .pair _ _ _, _ => Iff.rfl
  | .neg p, v => not_congr (PForm.eval_mapMem pi f U p v)
  | .conj p q, v =>
    and_congr (PForm.eval_mapMem pi f U p v) (PForm.eval_mapMem pi f U q v)
  | .ex x p, v =>
    exists_congr fun a => PForm.eval_mapMem pi f U p (Function.update v x a)

private def PForm.substMemAux {k₁ k₂ : ℕ} (off : ℕ) (sub : Fin k₁ → ℕ → ℕ → PForm k₂) :
    PForm k₁ → PForm k₂
  | .eq x y => .eq x y
  | .mem t x => sub t x off
  | .pair x y z => .pair x y z
  | .neg p => .neg (p.substMemAux off sub)
  | .conj p q => .conj (p.substMemAux off sub) (q.substMemAux off sub)
  | .ex x p => .ex x (p.substMemAux off sub)

private theorem PForm.eval_substMemAux {k₁ k₂ : ℕ} {M : Type} (pi : M → M → M)
    (U : Fin k₂ → Set M) (V : Fin k₁ → Set M) (off : ℕ)
    (sub : Fin k₁ → ℕ → ℕ → PForm k₂)
    (hsub : ∀ (t : Fin k₁) (x : ℕ), x < off → ∀ v : ℕ → M,
      (sub t x off).eval pi U v ↔ v x ∈ V t) :
    ∀ (p : PForm k₁), p.varBound ≤ off → ∀ v : ℕ → M,
      (p.substMemAux off sub).eval pi U v ↔ p.eval pi V v
  | .eq _ _, _, _ => Iff.rfl
  | .mem t x, hb, v => hsub t x (by simp only [PForm.varBound] at hb; omega) v
  | .pair _ _ _, _, _ => Iff.rfl
  | .neg p, hb, v => not_congr (PForm.eval_substMemAux pi U V off sub hsub p hb v)
  | .conj p q, hb, v =>
    and_congr
      (PForm.eval_substMemAux pi U V off sub hsub p
        (le_trans (Nat.le_max_left _ _) hb) v)
      (PForm.eval_substMemAux pi U V off sub hsub q
        (le_trans (Nat.le_max_right _ _) hb) v)
  | .ex x p, hb, v =>
    exists_congr fun a =>
      PForm.eval_substMemAux pi U V off sub hsub p
        (le_trans (Nat.le_max_right _ _) hb) (Function.update v x a)

private def diagFst {M : Type} (pi : M → M → M) (U : Set M) : Set M :=
  {a | pi a a ∈ U}

private def diagSnd {M : Type} (pi : M → M → M) (U : Set M) : Set M :=
  {a | ∃ b : M, b ≠ a ∧ pi a b ∈ U}

private def diagPack {M : Type} (pi : M → M → M) (A B : Set M) : Set M :=
  {z | (∃ a ∈ A, pi a a = z) ∨ (∃ a ∈ B, ∃ b : M, b ≠ a ∧ pi a b = z)}

private theorem diagFst_pack {M : Type} {pi : M → M → M}
    (hinj : ∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (A B : Set M) : diagFst pi (diagPack pi A B) = A := by
  ext x
  refine ⟨fun h => ?_, fun hx => Or.inl ⟨x, hx, rfl⟩⟩
  rcases h with ⟨a, ha, heq⟩ | ⟨a, _, b, hba, heq⟩
  · exact (hinj a a x x heq).1 ▸ ha
  · obtain ⟨h1, h2⟩ := hinj a b x x heq
    exact False.elim (hba (h2.trans h1.symm))

private theorem diagSnd_pack {M : Type} [Nontrivial M] {pi : M → M → M}
    (hinj : ∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (A B : Set M) : diagSnd pi (diagPack pi A B) = B := by
  ext x
  refine ⟨fun ⟨y, hyx, hy⟩ => ?_, fun hx => ?_⟩
  · rcases hy with ⟨a, _, heq⟩ | ⟨a, ha, b, _, heq⟩
    · obtain ⟨h1, h2⟩ := hinj a a x y heq
      exact False.elim (hyx (h2.symm.trans h1))
    · exact (hinj a b x y heq).1 ▸ ha
  · obtain ⟨y, hyx⟩ := exists_ne x
    exact ⟨y, hyx, Or.inr ⟨x, hx, y, hyx, rfl⟩⟩

private def compressAt {k : ℕ} (s : Fin k) (p : PForm (k + 1)) : PForm k :=
  p.substMemAux p.varBound fun t x off =>
    if h1 : t.1 < s.1 then
      PForm.mem ⟨t.1, lt_trans h1 s.2⟩ x
    else if _ : t.1 = s.1 then
      PForm.ex off (.conj (.pair x x off) (.mem s off))
    else if _ : t.1 = s.1 + 1 then
      PForm.ex off (.ex (off + 1)
        (.conj (.neg (.eq off x)) (.conj (.pair x off (off + 1)) (.mem s (off + 1)))))
    else
      PForm.mem ⟨t.1 - 1, by omega⟩ x

private def expandEnvAt {k : ℕ} {M : Type} (pi : M → M → M) (s : Fin k)
    (U : Fin k → Set M) (t : Fin (k + 1)) : Set M :=
  if h1 : t.1 < s.1 then U ⟨t.1, lt_trans h1 s.2⟩
  else if t.1 = s.1 then diagFst pi (U s)
  else if t.1 = s.1 + 1 then diagSnd pi (U s)
  else U ⟨t.1 - 1, by omega⟩

private theorem eval_compressAt {k : ℕ} {M : Type} (pi : M → M → M) (s : Fin k)
    (p : PForm (k + 1)) (U : Fin k → Set M) (v : ℕ → M) :
    (compressAt s p).eval pi U v ↔ p.eval pi (expandEnvAt pi s U) v := by
  let off := p.varBound
  refine PForm.eval_substMemAux pi U (expandEnvAt pi s U) off _
    (fun t x hx w => ?_) p le_rfl v
  have hne0 : off ≠ x := by omega
  have hne1 : off + 1 ≠ x := by omega
  have hne10 : off + 1 ≠ off := by omega
  by_cases h1 : t.1 < s.1
  · simp only [dif_pos h1, expandEnvAt, PForm.eval]
  · by_cases h2 : t.1 = s.1
    · simp only [dif_neg h1, dif_pos h2, if_pos h2, expandEnvAt, PForm.eval]
      exact ⟨fun ⟨z, hz, hm⟩ => by
          change pi (Function.update w off z x) (Function.update w off z x) =
            Function.update w off z off at hz
          change Function.update w off z off ∈ U s at hm
          rw [Function.update_of_ne hne0.symm, Function.update_self] at hz
          rw [Function.update_self] at hm; exact show pi (w x) (w x) ∈ U s from hz.symm ▸ hm,
        fun (hm : pi (w x) (w x) ∈ U s) => ⟨pi (w x) (w x), by
          change pi (Function.update w off _ x) (Function.update w off _ x) =
            Function.update w off _ off ∧ Function.update w off _ off ∈ U s
          rw [Function.update_of_ne hne0.symm, Function.update_self]; exact ⟨rfl, hm⟩⟩⟩
    · by_cases h3 : t.1 = s.1 + 1
      · simp only [dif_neg h1, dif_neg h2, if_neg h2, dif_pos h3, if_pos h3,
          expandEnvAt, PForm.eval]
        exact ⟨fun ⟨b, z, hb, hz, hm⟩ => by
            let w1 := Function.update (Function.update w off b) (off + 1) z
            change w1 off ≠ w1 x at hb
            change pi (w1 x) (w1 off) = w1 (off + 1) at hz; change w1 (off + 1) ∈ U s at hm
            simp only [w1, Function.update_of_ne hne1.symm, Function.update_of_ne hne0.symm,
              Function.update_of_ne hne10.symm, Function.update_self] at hb hz hm
            exact ⟨b, hb, show pi (w x) b ∈ U s from hz.symm ▸ hm⟩,
          fun ⟨b, hb, (hm : pi (w x) b ∈ U s)⟩ => ⟨b, pi (w x) b, by
            let w1 := Function.update (Function.update w off b) (off + 1) (pi (w x) b)
            change w1 off ≠ w1 x ∧ pi (w1 x) (w1 off) = w1 (off + 1) ∧ w1 (off + 1) ∈ U s
            simp only [w1, Function.update_of_ne hne1.symm, Function.update_of_ne hne0.symm,
              Function.update_of_ne hne10.symm, Function.update_self]
            exact ⟨hb, trivial, hm⟩⟩⟩
      · simp only [dif_neg h1, dif_neg h2, if_neg h2, dif_neg h3, if_neg h3,
          expandEnvAt, PForm.eval]
private def evalAlt {M : Type} : Bool → (k : ℕ) → ((Fin k → Set M) → Prop) → Prop
  | _, 0, P => P Fin.elim0
  | true, k + 1, P => ∃ U : Set M, evalAlt false k (fun rest => P (Fin.cons U rest))
  | false, k + 1, P => ∀ U : Set M, evalAlt true k (fun rest => P (Fin.cons U rest))

private theorem evalAlt_congr {M : Type} :
    ∀ (b : Bool) (k : ℕ) {P Q : (Fin k → Set M) → Prop},
      (∀ U, P U ↔ Q U) → (evalAlt b k P ↔ evalAlt b k Q)
  | _, 0, _, _, h => h Fin.elim0
  | true, k + 1, _, _, h =>
    exists_congr fun U => evalAlt_congr false k fun rest => h (Fin.cons U rest)
  | false, k + 1, _, _, h =>
    forall_congr' fun U => evalAlt_congr true k fun rest => h (Fin.cons U rest)

private theorem evalAlt_neg {M : Type} :
    ∀ (b : Bool) (k : ℕ) (P : (Fin k → Set M) → Prop),
      evalAlt (!b) k (fun U => ¬ P U) ↔ ¬ evalAlt b k P
  | _, 0, _ => Iff.rfl
  | true, k + 1, P => by
    simp only [Bool.not_true, evalAlt, not_exists]
    exact forall_congr' fun U => evalAlt_neg false k fun rest => P (Fin.cons U rest)
  | false, k + 1, P => by
    simp only [Bool.not_false, evalAlt]
    refine ⟨fun ⟨U, hU⟩ hall => (evalAlt_neg true k _).1 hU (hall U), fun h => ?_⟩
    have hex : ∃ U : Set M, ¬ evalAlt true k (fun rest => P (Fin.cons U rest)) :=
      Classical.byContradiction fun hne => h fun U =>
        Classical.byContradiction fun hn => hne ⟨U, hn⟩
    exact ⟨hex.choose, (evalAlt_neg true k _).2 hex.choose_spec⟩

private def joinEnv {M : Type} {n c : ℕ} (head : Fin n → Set M) (tail : Fin c → Set M)
    (i : Fin (n + c)) : Set M :=
  if h : i.1 < n then head ⟨i.1, h⟩ else tail ⟨i.1 - n, by omega⟩

private theorem joinEnv_cons {M : Type} {n c : ℕ} (U : Set M) (rest : Fin n → Set M)
    (tail : Fin c → Set M) (i : Fin (n + 1 + c)) :
    joinEnv (Fin.cons U rest) tail i =
      if _ : i.1 = 0 then U
      else joinEnv rest tail ⟨i.1 - 1, by omega⟩ := by
  by_cases h0 : i.1 = 0
  · have hlt : i.1 < n + 1 := by omega
    have hfi : (⟨i.1, hlt⟩ : Fin (n + 1)) = 0 := Fin.ext h0
    rw [dif_pos h0, joinEnv, dif_pos hlt, hfi, Fin.cons_zero]
  · simp only [joinEnv, h0, ↓reduceDIte]
    by_cases hlt : i.1 < n + 1
    · have hlt' : i.1 - 1 < n := by omega
      have hfi : (⟨i.1, hlt⟩ : Fin (n + 1)) = (⟨i.1 - 1, hlt'⟩ : Fin n).succ :=
        Fin.ext (by change i.1 = i.1 - 1 + 1; omega)
      simp only [dif_pos hlt, dif_pos hlt', hfi, Fin.cons_succ]
    · have hlt' : ¬ i.1 - 1 < n := by omega
      have hsub : i.1 - (n + 1) = i.1 - 1 - n := by omega
      simp only [dif_neg hlt, dif_neg hlt']
      exact congrArg tail (Fin.ext hsub)

private def bumpPForm {n c : ℕ} (p : PForm (n + c)) : PForm (n + 1 + c) :=
  p.mapMem fun i => ⟨i.1 + 1, by omega⟩

private theorem eval_bumpPForm {M : Type} (pi : M → M → M) {n c : ℕ} (p : PForm (n + c))
    (b : Bool) (tail : Fin c → Set M) (v : ℕ → M) :
    evalAlt b (n + 1) (fun H => (bumpPForm p).eval pi (joinEnv H tail) v) ↔
      evalAlt (!b) n (fun H => p.eval pi (joinEnv H tail) v) := by
  have hinner : ∀ (U : Set M) (rest : Fin n → Set M),
      (bumpPForm p).eval pi (joinEnv (Fin.cons U rest) tail) v ↔
        p.eval pi (joinEnv rest tail) v := fun U rest => by
    rw [bumpPForm, PForm.eval_mapMem]
    refine Iff.of_eq (congrArg (fun E => p.eval pi E v) (funext fun i => ?_))
    change joinEnv (Fin.cons U rest) tail ⟨i.1 + 1, by omega⟩ = joinEnv rest tail i
    simp only [joinEnv_cons, show ¬ i.1 + 1 = 0 by omega, ↓reduceDIte]
    rfl
  cases b
  · simp only [evalAlt, Bool.not_false]
    exact ⟨fun h => (evalAlt_congr true n (hinner ∅)).1 (h ∅),
      fun h U => (evalAlt_congr true n (hinner U)).2 h⟩
  · simp only [evalAlt, Bool.not_true]
    exact ⟨fun ⟨U, hU⟩ => (evalAlt_congr false n (hinner U)).1 hU,
      fun h => ⟨∅, (evalAlt_congr false n (hinner ∅)).2 h⟩⟩

private def disjAltPForm : (n : ℕ) → {c : ℕ} → PForm (n + c) → PForm (n + c) → PForm (n + c)
  | 0, _, p, q => p.disj q
  | n + 1, c, p, q =>
    let p' : PForm (n + (c + 2)) := p.mapMem fun i =>
      if h : i.1 = 0 then ⟨n + c, by omega⟩
      else if i.1 < n + 1 then ⟨i.1 - 1, by omega⟩
      else ⟨i.1 - 1, by omega⟩
    let q' : PForm (n + (c + 2)) := q.mapMem fun i =>
      if h : i.1 = 0 then ⟨n + c + 1, by omega⟩
      else ⟨i.1 - 1, by omega⟩
    let merged : PForm (n + (c + 2)) := disjAltPForm n p' q'
    let brought : PForm (n + 1 + c + 1) := merged.mapMem fun i =>
      if _ : i.1 = n + c then ⟨0, by omega⟩
      else if _ : i.1 = n + c + 1 then ⟨1, by omega⟩
      else ⟨i.1 + 2, by omega⟩
    compressAt ⟨0, by omega⟩ brought

private theorem eval_disjAltPForm {M : Type} [Nontrivial M] {pi : M → M → M}
    (hinj : ∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    ∀ (n : ℕ) (b : Bool) {c : ℕ} (p q : PForm (n + c)) (tail : Fin c → Set M) (v : ℕ → M),
      evalAlt b n (fun H => (disjAltPForm n p q).eval pi (joinEnv H tail) v) ↔
        evalAlt b n (fun H => p.eval pi (joinEnv H tail) v) ∨
          evalAlt b n (fun H => q.eval pi (joinEnv H tail) v)
  | 0, _, _, p, q, tail, v => PForm.eval_disj pi (joinEnv Fin.elim0 tail) p q v
  | n + 1, b, c, p, q, tail, v => by
    let extTail (U₁ U₂ : Set M) (j : Fin (c + 2)) : Set M :=
      if h : j.1 < c then tail ⟨j.1, h⟩
      else if j.1 = c then U₁
      else U₂
    have hstep : ∀ (U : Set M),
        evalAlt (!b) n (fun rest =>
          (disjAltPForm (n + 1) p q).eval pi (joinEnv (Fin.cons U rest) tail) v) ↔
          evalAlt (!b) n (fun rest =>
            p.eval pi (joinEnv (Fin.cons (diagFst pi U) rest) tail) v) ∨
          evalAlt (!b) n (fun rest =>
            q.eval pi (joinEnv (Fin.cons (diagSnd pi U) rest) tail) v) := fun U => by
      have hbr : ∀ rest : Fin n → Set M,
          (disjAltPForm (n + 1) p q).eval pi (joinEnv (Fin.cons U rest) tail) v ↔
            (disjAltPForm n _ _).eval pi
              (joinEnv rest (extTail (diagFst pi U) (diagSnd pi U))) v := fun rest => by
        simp only [disjAltPForm, eval_compressAt, PForm.eval_mapMem]
        refine Iff.of_eq (congrArg (fun E => (disjAltPForm n _ _).eval pi E v) (funext fun i => ?_))
        change expandEnvAt pi ⟨0, by omega⟩ (joinEnv (Fin.cons U rest) tail) _ = _
        have hi_lt : i.1 < n + (c + 2) := i.2
        by_cases hi1 : i.1 = n + c
        · simp only [dif_pos hi1]
          change diagFst pi (joinEnv (Fin.cons U rest) tail ⟨0, by omega⟩) =
            joinEnv rest (extTail (diagFst pi U) (diagSnd pi U)) i
          rw [joinEnv_cons, dif_pos rfl]
          dsimp only [joinEnv, extTail]
          rw [dif_neg (by omega : ¬ i.1 < n), dif_neg (by omega : ¬ i.1 - n < c),
            if_pos (by omega : i.1 - n = c)]
        · by_cases hi2 : i.1 = n + c + 1
          · simp only [dif_neg hi1, dif_pos hi2]
            change diagSnd pi (joinEnv (Fin.cons U rest) tail ⟨0, by omega⟩) =
              joinEnv rest (extTail (diagFst pi U) (diagSnd pi U)) i
            rw [joinEnv_cons, dif_pos rfl]
            dsimp only [joinEnv, extTail]
            rw [dif_neg (by omega : ¬ i.1 < n), dif_neg (by omega : ¬ i.1 - n < c),
              if_neg (by omega : ¬ i.1 - n = c)]
          · simp only [dif_neg hi1, dif_neg hi2]
            dsimp only [expandEnvAt]
            rw [dif_neg (Nat.not_lt_zero _), if_neg (by omega : ¬ i.1 + 2 = 0),
              if_neg (by omega : ¬ i.1 + 2 = 1)]
            change joinEnv (Fin.cons U rest) tail ⟨i.1 + 1, by omega⟩ = _
            rw [joinEnv_cons, dif_neg (Nat.succ_ne_zero i.1)]
            dsimp only [joinEnv, extTail]
            by_cases hin : i.1 < n
            · rw [dif_pos (show i.1 + 1 - 1 < n by omega), dif_pos hin]
              exact congrArg rest (Fin.ext (Nat.add_sub_cancel i.1 1))
            · rw [dif_neg (show ¬ i.1 + 1 - 1 < n by omega), dif_neg hin,
                dif_pos (show i.1 - n < c by omega)]
              exact congrArg tail (Fin.ext (by change i.1 + 1 - 1 - n = i.1 - n; omega))
      have hp' : ∀ (U₁ U₂ : Set M) (rest : Fin n → Set M),
          (PForm.mapMem (fun i : Fin (n + 1 + c) =>
            if _ : i.1 = 0 then ⟨n + c, by omega⟩
            else if i.1 < n + 1 then ⟨i.1 - 1, by omega⟩
            else ⟨i.1 - 1, by omega⟩) p).eval pi (joinEnv rest (extTail U₁ U₂)) v ↔
          p.eval pi (joinEnv (Fin.cons U₁ rest) tail) v := fun U₁ U₂ rest => by
        rw [PForm.eval_mapMem]
        refine Iff.of_eq (congrArg (fun E => p.eval pi E v) (funext fun i => ?_))
        change joinEnv rest (extTail U₁ U₂) _ = joinEnv (Fin.cons U₁ rest) tail i
        rw [joinEnv_cons]
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceDIte, ↓reduceIte, joinEnv, show ¬ n + c < n by omega,
            extTail, show n + c - n = c by omega, Nat.lt_irrefl]
        · have hite : (if i.1 < n + 1 then (⟨i.1 - 1, by omega⟩ : Fin (n + (c + 2)))
            else ⟨i.1 - 1, by omega⟩) = ⟨i.1 - 1, by omega⟩ := by split_ifs <;> rfl
          simp only [h0, ↓reduceDIte, hite, joinEnv]
          by_cases hin : i.1 - 1 < n
          · simp only [dif_pos hin]
          · have hltc : i.1 - 1 - n < c := by omega
            simp only [dif_neg hin, extTail, dif_pos hltc]
      have hq' : ∀ (U₁ U₂ : Set M) (rest : Fin n → Set M),
          (PForm.mapMem (fun i : Fin (n + 1 + c) =>
            if _ : i.1 = 0 then ⟨n + c + 1, by omega⟩
            else ⟨i.1 - 1, by omega⟩) q).eval pi (joinEnv rest (extTail U₁ U₂)) v ↔
          q.eval pi (joinEnv (Fin.cons U₂ rest) tail) v := fun U₁ U₂ rest => by
        rw [PForm.eval_mapMem]
        refine Iff.of_eq (congrArg (fun E => q.eval pi E v) (funext fun i => ?_))
        change joinEnv rest (extTail U₁ U₂) _ = joinEnv (Fin.cons U₂ rest) tail i
        rw [joinEnv_cons]
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceDIte, ↓reduceIte, joinEnv, show ¬ n + c + 1 < n by omega,
            extTail, show n + c + 1 - n = c + 1 by omega, show ¬ c + 1 < c by omega,
            show ¬ c + 1 = c by omega]
        · simp only [h0, ↓reduceDIte, joinEnv]
          by_cases hin : i.1 - 1 < n
          · simp only [dif_pos hin]
          · have hltc : i.1 - 1 - n < c := by omega
            simp only [dif_neg hin, extTail, dif_pos hltc]
      exact (evalAlt_congr (!b) n hbr).trans
        ((eval_disjAltPForm hinj n (!b) _ _ _ v).trans
          (or_congr (evalAlt_congr (!b) n (hp' _ _)) (evalAlt_congr (!b) n (hq' _ _))))
    cases b
    · simp only [evalAlt]
      refine ⟨fun hall => Classical.byContradiction fun hnor => ?_,
        fun h U => (hstep U).2 (h.elim (fun h1 => Or.inl (h1 _)) (fun h2 => Or.inr (h2 _)))⟩
      have h1 : ∃ U₁, ¬ evalAlt true n (fun r => p.eval pi (joinEnv (Fin.cons U₁ r) tail) v) :=
        Classical.byContradiction fun h => hnor (Or.inl fun U₁ =>
          Classical.byContradiction fun h' => h ⟨U₁, h'⟩)
      have h2 : ∃ U₂, ¬ evalAlt true n (fun r => q.eval pi (joinEnv (Fin.cons U₂ r) tail) v) :=
        Classical.byContradiction fun h => hnor (Or.inr fun U₂ =>
          Classical.byContradiction fun h' => h ⟨U₂, h'⟩)
      obtain ⟨U₁, hU₁⟩ := h1
      obtain ⟨U₂, hU₂⟩ := h2
      rcases (hstep (diagPack pi U₁ U₂)).1 (hall (diagPack pi U₁ U₂)) with hp | hq
      · rw [diagFst_pack hinj] at hp; exact hU₁ hp
      · rw [diagSnd_pack hinj] at hq; exact hU₂ hq
    · simp only [evalAlt]
      refine ⟨fun ⟨U, hU⟩ => ((hstep U).1 hU).elim (fun h => Or.inl ⟨_, h⟩)
          (fun h => Or.inr ⟨_, h⟩),
        fun h => ?_⟩
      rcases h with ⟨U₁, hU₁⟩ | ⟨U₂, hU₂⟩
      · refine ⟨diagPack pi U₁ ∅, (hstep _).2 (Or.inl ?_)⟩
        rwa [diagFst_pack hinj]
      · refine ⟨diagPack pi ∅ U₂, (hstep _).2 (Or.inr ?_)⟩
        rwa [diagSnd_pack hinj]

private theorem eval_pform_congr_lt {k : ℕ} {M : Type} (pi : M → M → M) (U : Fin k → Set M) :
    ∀ (p : PForm k) {v₁ v₂ : ℕ → M}, (∀ z < p.varBound, v₁ z = v₂ z) →
      (p.eval pi U v₁ ↔ p.eval pi U v₂)
  | .eq a b, v₁, v₂, h => by
    simp only [PForm.varBound] at h; change v₁ a = v₁ b ↔ v₂ a = v₂ b
    rw [h a (by omega), h b (by omega)]
  | .mem t a, v₁, v₂, h => by
    simp only [PForm.varBound] at h; change v₁ a ∈ U t ↔ v₂ a ∈ U t; rw [h a (by omega)]
  | .pair a b c, v₁, v₂, h => by
    simp only [PForm.varBound] at h; change pi (v₁ a) (v₁ b) = v₁ c ↔ pi (v₂ a) (v₂ b) = v₂ c
    rw [h a (by omega), h b (by omega), h c (by omega)]
  | .neg q, _, _, h => not_congr (eval_pform_congr_lt pi U q h)
  | .conj q r, _, _, h => and_congr
    (eval_pform_congr_lt pi U q fun z hz => h z (lt_of_lt_of_le hz (Nat.le_max_left _ _)))
    (eval_pform_congr_lt pi U r fun z hz => h z (lt_of_lt_of_le hz (Nat.le_max_right _ _)))
  | .ex y q, _, _, h => exists_congr fun a => eval_pform_congr_lt pi U q fun z hz => by
    by_cases hzy : z = y
    · subst hzy; simp only [Function.update_self]
    · simp only [Function.update_of_ne hzy]
      exact h z (lt_of_lt_of_le hz (Nat.le_max_right _ _))

private def skolemAux {k : ℕ} (x off : ℕ) (bd : Bool) : PForm (k + 1) → PForm (k + 1)
  | .eq a b => .eq (if bd ∧ a = x then off else a) (if bd ∧ b = x then off else b)
  | .pair a b c => .pair (if bd ∧ a = x then off else a) (if bd ∧ b = x then off else b)
      (if bd ∧ c = x then off else c)
  | .mem t y =>
      let y' := if bd ∧ y = x then off else y
      if t.1 = 0 then .ex (off + 1) (.conj (.pair x y' (off + 1)) (.mem 0 (off + 1)))
      else .mem t y'
  | .neg q => .neg (skolemAux x off bd q)
  | .conj q r => .conj (skolemAux x off bd q) (skolemAux x off bd r)
  | .ex y q =>
      if y = x then .ex off (skolemAux x off true q)
      else .ex y (skolemAux x off bd q)

private def skolemSlot0 {k : ℕ} (x : ℕ) (p : PForm (k + 1)) : PForm (k + 1) :=
  skolemAux x (max p.varBound (x + 1)) false p

private theorem eval_skolemAux {k : ℕ} {M : Type} (pi : M → M → M) (x off : ℕ) (a₀ : M)
    (hx : x < off) (W : Set M) (rest : Fin k → Set M) :
    ∀ (p : PForm (k + 1)), p.varBound ≤ off → ∀ (bd : Bool) (w : ℕ → M), w x = a₀ →
      ((skolemAux x off bd p).eval pi (Fin.cons W rest) w ↔
        p.eval pi (Fin.cons {y : M | pi a₀ y ∈ W} rest)
          (fun z => if bd ∧ z = x then w off else w z))
  | .eq a b, _, bd, w, _ => by
    have h1 (u : ℕ) : w (if bd ∧ u = x then off else u) = if bd ∧ u = x then w off else w u := by
      split_ifs <;> rfl
    change w _ = w _ ↔ _ = _; rw [h1 a, h1 b]
  | .pair a b c, _, bd, w, _ => by
    have h1 (u : ℕ) : w (if bd ∧ u = x then off else u) = if bd ∧ u = x then w off else w u := by
      split_ifs <;> rfl
    change pi (w _) (w _) = w _ ↔ pi _ _ = _; rw [h1 a, h1 b, h1 c]
  | .mem t y, hb, bd, w, hwx => by
    let y' := if bd ∧ y = x then off else y
    have hy' : y' < off + 1 := by
      simp only [PForm.varBound] at hb
      by_cases h : bd ∧ y = x
      · have : y' = off := if_pos h; omega
      · have : y' = y := if_neg h; omega
    have hwy : w y' = if bd ∧ y = x then w off else w y := by
      by_cases h : bd ∧ y = x
      · change w (if bd ∧ y = x then off else y) = _; rw [if_pos h, if_pos h]
      · change w (if bd ∧ y = x then off else y) = _; rw [if_neg h, if_neg h]
    by_cases ht : t.1 = 0
    · have htf : t = 0 := Fin.ext ht
      have hnex : x ≠ off + 1 := by omega
      have hney : y' ≠ off + 1 := by omega
      rw [htf]; simp only [skolemAux, Fin.val_zero, ↓reduceIte, PForm.eval, Fin.cons_zero]
      change _ ↔ pi a₀ (if bd ∧ y = x then w off else w y) ∈ W; rw [← hwy]
      exact ⟨fun ⟨z, hz, hm⟩ => by
          change pi (Function.update w (off + 1) z x) (Function.update w (off + 1) z y') =
            Function.update w (off + 1) z (off + 1) at hz
          change Function.update w (off + 1) z (off + 1) ∈ W at hm
          rw [Function.update_of_ne hnex, Function.update_of_ne hney,
            Function.update_self, hwx] at hz
          rw [Function.update_self] at hm; exact hz.symm ▸ hm,
        fun hm => ⟨pi a₀ (w y'), by
          change pi (Function.update w (off + 1) _ x) (Function.update w (off + 1) _ y') =
            Function.update w (off + 1) _ (off + 1) ∧ Function.update w (off + 1) _ (off + 1) ∈ W
          rw [Function.update_of_ne hnex, Function.update_of_ne hney,
            Function.update_self, hwx]; exact ⟨rfl, hm⟩⟩⟩
    · obtain ⟨t', rfl⟩ := Fin.eq_succ_of_ne_zero (fun h => ht (congrArg Fin.val h))
      simp only [skolemAux, ht, ↓reduceIte, PForm.eval, Fin.cons_succ]
      exact Iff.of_eq (congrArg (· ∈ rest t') hwy)
  | .neg q, hb, bd, w, hwx => not_congr (eval_skolemAux pi x off a₀ hx W rest q hb bd w hwx)
  | .conj q r, hb, bd, w, hwx =>
    and_congr (eval_skolemAux pi x off a₀ hx W rest q (le_trans (Nat.le_max_left _ _) hb) bd w hwx)
      (eval_skolemAux pi x off a₀ hx W rest r (le_trans (Nat.le_max_right _ _) hb) bd w hwx)
  | .ex y q, hb, bd, w, hwx => by
    simp only [PForm.varBound] at hb
    have hbq : q.varBound ≤ off := le_trans (Nat.le_max_right _ _) hb
    have hyo : y < off := lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.le_max_left _ _)) hb
    by_cases hyx : y = x
    · subst hyx
      simp only [skolemAux, ↓reduceIte, PForm.eval]
      refine exists_congr fun b => (eval_skolemAux pi y off a₀ hx W rest q hbq true
        (Function.update w off b) (by rw [Function.update_of_ne (ne_of_lt hx)]; exact hwx)).trans ?_
      refine eval_pform_congr_lt pi _ q fun z hz => ?_
      by_cases hzy : z = y
      · subst hzy; simp only [true_and, ↓reduceIte, Function.update_self]
      · have hzo : z ≠ off := ne_of_lt (lt_of_lt_of_le hz hbq)
        simp only [hzy, and_false, ↓reduceIte, Function.update_of_ne hzy,
          Function.update_of_ne hzo]
    · simp only [skolemAux, hyx, ↓reduceIte, PForm.eval]
      refine exists_congr fun b => (eval_skolemAux pi x off a₀ hx W rest q hbq bd
        (Function.update w y b) (by rw [Function.update_of_ne (Ne.symm hyx)]; exact hwx)).trans ?_
      refine eval_pform_congr_lt pi _ q fun z _ => ?_
      by_cases hzy : z = y
      · subst hzy; simp only [hyx, and_false, ↓reduceIte, Function.update_self]
      · by_cases hbd : bd ∧ z = x
        · rw [if_pos hbd, Function.update_of_ne (ne_of_lt hyo).symm, Function.update_of_ne hzy]
          exact (if_pos hbd).symm
        · simp only [hbd, ↓reduceIte, Function.update_of_ne hzy]

private theorem eval_skolemSlot0 {k : ℕ} {M : Type} (pi : M → M → M) (x : ℕ)
    (p : PForm (k + 1)) (W : Set M) (rest : Fin k → Set M) (v : ℕ → M) :
    (skolemSlot0 x p).eval pi (Fin.cons W rest) v ↔
      p.eval pi (Fin.cons {y : M | pi (v x) y ∈ W} rest) v :=
  (eval_skolemAux pi x (max p.varBound (x + 1)) (v x)
    (Nat.lt_of_succ_le (Nat.le_max_right _ _)) W rest p (Nat.le_max_left _ _) false v rfl).trans
    (by simp only [Bool.false_eq_true, false_and, ↓reduceIte])

private def allFOAltPForm : (n : ℕ) → Bool → {c : ℕ} → ℕ → PForm (n + c) → PForm (n + c)
  | 0, _, _, x, p => p.all x
  | n + 1, false, c, x, p =>
    let pShift : PForm (n + (c + 1)) := p.mapMem fun i =>
      if _ : i.1 = 0 then ⟨n + c, by omega⟩ else ⟨i.1 - 1, by omega⟩
    let q : PForm (n + (c + 1)) := allFOAltPForm n true x pShift
    q.mapMem fun i => if _ : i.1 = n + c then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩
  | n + 1, true, c, x, p =>
    let ps : PForm (n + 1 + c) :=
      (skolemSlot0 x (p.mapMem (Fin.cast (Nat.add_right_comm n 1 c)))).mapMem
        (Fin.cast (Nat.add_right_comm n 1 c).symm)
    let pShift : PForm (n + (c + 1)) := ps.mapMem fun i =>
      if _ : i.1 = 0 then ⟨n + c, by omega⟩ else ⟨i.1 - 1, by omega⟩
    let q : PForm (n + (c + 1)) := allFOAltPForm n false x pShift
    q.mapMem fun i => if _ : i.1 = n + c then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩

private theorem eval_allFOAltPForm {M : Type} {pi : M → M → M}
    (hinj : ∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    ∀ (n : ℕ) (b : Bool) {c : ℕ} (x : ℕ) (p : PForm (n + c))
      (tail : Fin c → Set M) (v : ℕ → M),
      evalAlt b n (fun H => (allFOAltPForm n b x p).eval pi (joinEnv H tail) v) ↔
        ∀ a : M, evalAlt b n (fun H => p.eval pi (joinEnv H tail) (Function.update v x a))
  | 0, _, _, x, p, tail, v => PForm.eval_all pi _ x p v
  | n + 1, false, c, x, p, tail, v => by
    let extT (U : Set M) (j : Fin (c + 1)) : Set M :=
      if h : j.1 < c then tail ⟨j.1, h⟩ else U
    have hsh : ∀ (U : Set M) (rest : Fin n → Set M) (w : ℕ → M) (r : PForm (n + 1 + c)),
        (r.mapMem fun i : Fin (n + 1 + c) =>
          if _ : i.1 = 0 then (⟨n + c, by omega⟩ : Fin (n + (c + 1)))
          else ⟨i.1 - 1, by omega⟩).eval pi (joinEnv rest (extT U)) w ↔
        r.eval pi (joinEnv (Fin.cons U rest) tail) w := fun U rest w r => by
      rw [PForm.eval_mapMem]
      refine Iff.of_eq (congrArg (fun E => r.eval pi E w) (funext fun i => ?_))
      change joinEnv rest (extT U) _ = joinEnv (Fin.cons U rest) tail i
      rw [joinEnv_cons]
      have hi_lt : i.1 < n + 1 + c := i.2
      by_cases h0 : i.1 = 0
      · simp only [dif_pos h0, joinEnv, extT]
        rw [dif_neg (by omega : ¬ n + c < n), dif_neg (by omega : ¬ n + c - n < c)]
      · simp only [dif_neg h0, joinEnv, extT]
        by_cases hin : i.1 - 1 < n
        · simp only [dif_pos hin]
        · simp only [dif_neg hin, dif_pos (by omega : i.1 - 1 - n < c)]
    have hunsh : ∀ (U : Set M) (rest : Fin n → Set M) (q : PForm (n + (c + 1))),
        (q.mapMem fun i : Fin (n + (c + 1)) =>
          if _ : i.1 = n + c then (⟨0, by omega⟩ : Fin (n + 1 + c))
          else ⟨i.1 + 1, by omega⟩).eval pi (joinEnv (Fin.cons U rest) tail) v ↔
        q.eval pi (joinEnv rest (extT U)) v := fun U rest q => by
      rw [PForm.eval_mapMem]
      refine Iff.of_eq (congrArg (fun E => q.eval pi E v) (funext fun i => ?_))
      change joinEnv (Fin.cons U rest) tail _ = joinEnv rest (extT U) i
      have hi_lt : i.1 < n + (c + 1) := i.2
      dsimp only
      by_cases hnc : i.1 = n + c
      · rw [dif_pos hnc, joinEnv_cons, dif_pos rfl]; dsimp only [joinEnv, extT]
        rw [dif_neg (by omega : ¬ i.1 < n), dif_neg (by omega : ¬ i.1 - n < c)]
      · rw [dif_neg hnc, joinEnv_cons, dif_neg (Nat.succ_ne_zero i.1)]
        dsimp only [joinEnv, extT]
        by_cases hin : i.1 < n
        · rw [dif_pos (show i.1 + 1 - 1 < n by omega), dif_pos hin]
          exact congrArg rest (Fin.ext (Nat.add_sub_cancel i.1 1))
        · rw [dif_neg (show ¬ i.1 + 1 - 1 < n by omega), dif_neg hin,
            dif_pos (show i.1 - n < c by omega)]
          exact congrArg tail (Fin.ext (by change i.1 + 1 - 1 - n = i.1 - n; omega))
    exact (forall_congr' fun U =>
      (evalAlt_congr true n fun rest => hunsh U rest _).trans
        ((eval_allFOAltPForm hinj n true x _ (extT U) v).trans
          (forall_congr' fun a => evalAlt_congr true n fun rest =>
            hsh U rest (Function.update v x a) p))).trans forall_comm
  | n + 1, true, c, x, p, tail, v => by
    let extT (U : Set M) (j : Fin (c + 1)) : Set M :=
      if h : j.1 < c then tail ⟨j.1, h⟩ else U
    have hrc := Nat.add_right_comm n 1 c
    have hjoinCons : ∀ (W : Set M) (rest : Fin n → Set M),
        joinEnv (Fin.cons W rest) tail ∘ Fin.cast hrc.symm =
          Fin.cons W (joinEnv rest tail) :=
      fun W rest => funext fun i => Fin.cases
        (by change joinEnv (Fin.cons W rest) tail ⟨0, by omega⟩ = W
            rw [joinEnv_cons]; exact dif_pos rfl)
        (fun j => by change joinEnv (Fin.cons W rest) tail ⟨j.1 + 1, by omega⟩ = joinEnv rest tail j
                     rw [joinEnv_cons, dif_neg (Nat.succ_ne_zero j.1)]; rfl) i
    have hsk : ∀ (W : Set M) (rest : Fin n → Set M) (a : M),
        ((skolemSlot0 x (p.mapMem (Fin.cast hrc))).mapMem (Fin.cast hrc.symm)).eval pi
          (joinEnv (Fin.cons W rest) tail) (Function.update v x a) ↔
          p.eval pi (joinEnv (Fin.cons {y : M | pi a y ∈ W} rest) tail)
            (Function.update v x a) := fun W rest a => by
      rw [PForm.eval_mapMem, hjoinCons W rest,
        eval_skolemSlot0 pi x (p.mapMem (Fin.cast hrc)) W _ (Function.update v x a),
        PForm.eval_mapMem]
      simp only [Function.update_self]
      refine Iff.of_eq (congrArg (fun E => p.eval pi E (Function.update v x a)) (funext
        fun i => ?_))
      by_cases h0 : i.1 = 0
      · have hci : Fin.cast hrc i = 0 := Fin.ext h0
        change (Fin.cons _ _ : Fin (n + c + 1) → Set M) (Fin.cast hrc i) = _
        rw [hci, Fin.cons_zero]
        exact ((joinEnv_cons {y | pi a y ∈ W} rest tail i).trans (dif_pos h0)).symm
      · have hci : Fin.cast hrc i = (⟨i.1 - 1, by omega⟩ : Fin (n + c)).succ :=
          Fin.ext (by change i.1 = i.1 - 1 + 1; omega)
        change (Fin.cons _ _ : Fin (n + c + 1) → Set M) (Fin.cast hrc i) = _
        rw [hci, Fin.cons_succ]; symm
        exact (joinEnv_cons {y | pi a y ∈ W} rest tail i).trans (dif_neg h0)
    have hstep : ∀ W : Set M,
        evalAlt false n (fun rest =>
          (allFOAltPForm (n + 1) true x p).eval pi (joinEnv (Fin.cons W rest) tail) v) ↔
          ∀ a : M, evalAlt false n (fun rest =>
            p.eval pi (joinEnv (Fin.cons {y : M | pi a y ∈ W} rest) tail)
              (Function.update v x a)) := fun W => by
      have hunsh : ∀ rest : Fin n → Set M,
          (allFOAltPForm (n + 1) true x p).eval pi (joinEnv (Fin.cons W rest) tail) v ↔
            (allFOAltPForm n false x _).eval pi (joinEnv rest (extT W)) v := fun rest => by
        simp only [allFOAltPForm, PForm.eval_mapMem]
        refine Iff.of_eq (congrArg (fun E => (allFOAltPForm n false x _).eval pi E v)
          (funext fun i => ?_))
        change joinEnv (Fin.cons W rest) tail _ = joinEnv rest (extT W) i
        have hi_lt : i.1 < n + (c + 1) := i.2
        dsimp only
        by_cases hnc : i.1 = n + c
        · rw [dif_pos hnc, joinEnv_cons, dif_pos rfl]; dsimp only [joinEnv, extT]
          rw [dif_neg (by omega : ¬ i.1 < n), dif_neg (by omega : ¬ i.1 - n < c)]
        · rw [dif_neg hnc, joinEnv_cons, dif_neg (Nat.succ_ne_zero i.1)]
          dsimp only [joinEnv, extT]
          by_cases hin : i.1 < n
          · rw [dif_pos (show i.1 + 1 - 1 < n by omega), dif_pos hin]
            exact congrArg rest (Fin.ext (Nat.add_sub_cancel i.1 1))
          · rw [dif_neg (show ¬ i.1 + 1 - 1 < n by omega), dif_neg hin,
              dif_pos (show i.1 - n < c by omega)]
            exact congrArg tail (Fin.ext (by change i.1 + 1 - 1 - n = i.1 - n; omega))
      have hsh : ∀ (rest : Fin n → Set M) (a : M),
          (PForm.mapMem (fun i : Fin (n + 1 + c) =>
            if _ : i.1 = 0 then (⟨n + c, by omega⟩ : Fin (n + (c + 1)))
            else ⟨i.1 - 1,
              by omega⟩) ((skolemSlot0 x (p.mapMem (Fin.cast hrc))).mapMem
                (Fin.cast hrc.symm))).eval pi
            (joinEnv rest (extT W)) (Function.update v x a) ↔
          p.eval pi (joinEnv (Fin.cons {y : M | pi a y ∈ W} rest) tail)
            (Function.update v x a) := fun rest a => by
        refine (PForm.eval_mapMem pi _ _ _ _).trans (Iff.trans ?_ (hsk W rest a))
        refine Iff.of_eq (congrArg (fun E => ((skolemSlot0 x (p.mapMem (Fin.cast hrc))).mapMem
          (Fin.cast hrc.symm)).eval pi E _) (funext fun i => ?_))
        change joinEnv rest (extT W) _ = joinEnv (Fin.cons W rest) tail i
        rw [joinEnv_cons]
        by_cases h0 : i.1 = 0
        · simp only [dif_pos h0, joinEnv, show ¬ n + c < n by omega, ↓reduceDIte,
            extT, show n + c - n = c by omega, Nat.lt_irrefl]
        · simp only [dif_neg h0, joinEnv]
          by_cases hin : i.1 - 1 < n
          · simp only [dif_pos hin]
          · simp only [dif_neg hin, extT, dif_pos (show i.1 - 1 - n < c by omega)]
      exact (evalAlt_congr false n hunsh).trans
        ((eval_allFOAltPForm hinj n false x _ (extT W) v).trans
          (forall_congr' fun a => evalAlt_congr false n fun rest => hsh rest a))
    simp only [evalAlt]
    refine ⟨fun ⟨W, hW⟩ a => ⟨{y | pi a y ∈ W}, (hstep W).1 hW a⟩, fun hall => ?_⟩
    choose U hU using hall
    let W : Set M := {z | ∃ a : M, ∃ y ∈ U a, pi a y = z}
    refine ⟨W, (hstep W).2 fun a => ?_⟩
    have hslice : ({y : M | pi a y ∈ W} : Set M) = U a := by
      ext y
      refine ⟨fun ⟨a', y', hy', heq⟩ => ?_, fun hy => ⟨a, y, hy, rfl⟩⟩
      obtain ⟨ha, hy⟩ := hinj a' y' a y heq
      subst ha; subst hy; exact hy'
    rw [hslice]
    exact hU a

private def tupleCode {M : Type} (pi : M → M → M) : (r : ℕ) → (Fin (r + 1) → M) → M
  | 0, f => f 0
  | r + 1, f => pi (f 0) (tupleCode pi r (Fin.tail f))

private theorem tupleCode_injective {M : Type} {pi : M → M → M}
    (hinj : ∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    ∀ (r : ℕ) {f g : Fin (r + 1) → M}, tupleCode pi r f = tupleCode pi r g → f = g
  | 0, f, g, h => funext fun i => Fin.cases h (fun j => Fin.elim0 j) i
  | r + 1, f, g, h => by
    obtain ⟨h0, ht⟩ := hinj _ _ _ _ h
    have htail := tupleCode_injective hinj r ht
    exact funext fun i => Fin.cases h0 (fun j => congrFun htail j) i

private def encodeRel {M : Type} (pi : M → M → M) : (r : ℕ) → Set (Fin r → M) → Set M
  | 0, S => fun _ => (Fin.elim0 : Fin 0 → M) ∈ S
  | r + 1, S => {z | ∃ f ∈ S, tupleCode pi r f = z}

private def decodeRel {M : Type} (pi : M → M → M) : (r : ℕ) → Set M → Set (Fin r → M)
  | 0, V => fun _ => V.Nonempty
  | r + 1, V => { f | tupleCode pi r f ∈ V }

private theorem decodeRel_encodeRel {M : Type} [Nonempty M] {pi : M → M → M}
    (hinj : ∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    ∀ (r : ℕ) (S : Set (Fin r → M)), decodeRel pi r (encodeRel pi r S) = S
  | 0, S => by
    ext f
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hf
    exact ⟨fun ⟨_, hx⟩ => hx, fun hs => ⟨Classical.arbitrary M, hs⟩⟩
  | r + 1, S => by
    ext f
    refine ⟨fun ⟨g, hg, heq⟩ => (tupleCode_injective hinj r heq) ▸ hg,
      fun hf => ⟨f, hf, rfl⟩⟩

private def tupleMemAux {k : ℕ} (slot : Fin k) :
    (r : ℕ) → (Fin (r + 1) → ℕ) → ℕ → PForm k
  | 0, xs, _ => .mem slot (xs 0)
  | r + 1, xs, off =>
      .ex off (.conj (tuplePairChain r (Fin.tail xs) off (off + 1))
        (.ex (off + r + 2) (.conj (.pair (xs 0) off (off + r + 2)) (.mem slot (off + r + 2)))))
where
  tuplePairChain : (r : ℕ) → (Fin (r + 1) → ℕ) → ℕ → ℕ → PForm k
    | 0, xs, out, _ => .eq out (xs 0)
    | r + 1, xs, out, off =>
        .ex off (.conj (tuplePairChain r (Fin.tail xs) off (off + 1))
          (.pair (xs 0) off out))

private theorem eval_tuplePairChain {k : ℕ} {M : Type} (pi : M → M → M) (U : Fin k → Set M) :
    ∀ (r : ℕ) (xs : Fin (r + 1) → ℕ) (out off : ℕ),
      (∀ i, xs i < out) → out < off → ∀ v : ℕ → M,
        (tupleMemAux.tuplePairChain r xs out off).eval pi U v ↔
          v out = tupleCode pi r (fun i => v (xs i))
  | 0, xs, out, _, _, _, v => Iff.rfl
  | r + 1, xs, out, off, hxs, hoff, v => by
    simp only [tupleMemAux.tuplePairChain, PForm.eval]
    have hxs' : ∀ i : Fin (r + 1), Fin.tail xs i < off :=
      fun i => lt_trans (hxs i.succ) hoff
    have hne_out : off ≠ out := by omega
    have hne_x0 : off ≠ xs 0 := ne_of_gt (lt_trans (hxs 0) hoff)
    have htail : ∀ a : M, (fun i => Function.update v off a (Fin.tail xs i)) =
        fun i => v (Fin.tail xs i) := fun a =>
      funext fun i => Function.update_of_ne (ne_of_lt (hxs' i)) a v
    refine ⟨fun ⟨a, h1, h2⟩ => ?_, fun h => ?_⟩
    · have ha := (eval_tuplePairChain pi U r (Fin.tail xs) off (off + 1) hxs'
        (by omega) (Function.update v off a)).1 h1
      simp only [Function.update_self, htail a] at ha
      simp only [Function.update_of_ne hne_x0.symm, Function.update_self,
        Function.update_of_ne hne_out.symm] at h2
      rw [← h2, ha]; rfl
    · let a := tupleCode pi r (fun i => v (Fin.tail xs i))
      refine ⟨a, ?_, ?_⟩
      · refine (eval_tuplePairChain pi U r (Fin.tail xs) off (off + 1) hxs'
          (by omega) (Function.update v off a)).2 ?_
        simp only [Function.update_self, htail a]; rfl
      · simp only [Function.update_of_ne hne_x0.symm, Function.update_self,
          Function.update_of_ne hne_out.symm, h]
        rfl

private def maxFinVar : {r : ℕ} → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, xs => max (xs 0 + 1) (maxFinVar (Fin.tail xs))

private theorem lt_maxFinVar : ∀ {r : ℕ} (xs : Fin r → ℕ) (i : Fin r), xs i < maxFinVar xs
  | _ + 1, xs, i =>
    Fin.cases (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _))
      (fun j => lt_of_lt_of_le (lt_maxFinVar (Fin.tail xs) j) (Nat.le_max_right _ _)) i

private def tupleMemPForm {k : ℕ} (slot : Fin k) : (r : ℕ) → (Fin r → ℕ) → PForm k
  | 0, _ => .ex 0 (.mem slot 0)
  | r + 1, xs =>
      let off := maxFinVar xs
      .ex off (.conj (tupleMemAux.tuplePairChain r xs off (off + 1)) (.mem slot off))

private theorem eval_tupleMemPForm {k : ℕ} {M : Type} (pi : M → M → M) (U : Fin k → Set M)
    (slot : Fin k) :
    ∀ (r : ℕ) (xs : Fin r → ℕ) (v : ℕ → M),
      (tupleMemPForm slot r xs).eval pi U v ↔ (fun i => v (xs i)) ∈ decodeRel pi r (U slot)
  | 0, _, v => by
    simp only [tupleMemPForm, PForm.eval, Function.update_self, decodeRel]
    rfl
  | r + 1, xs, v => by
    let off := maxFinVar xs
    have hxs : ∀ i, xs i < off := lt_maxFinVar xs
    have htail : ∀ a : M, (fun i => Function.update v off a (xs i)) = fun i => v (xs i) :=
      fun a => funext fun i => Function.update_of_ne (ne_of_lt (hxs i)) a v
    simp only [tupleMemPForm, PForm.eval]
    refine ⟨fun ⟨a, h1, h2⟩ => ?_, fun h => ?_⟩
    · have ha := (eval_tuplePairChain pi U r xs off (off + 1) hxs
        (by omega) (Function.update v off a)).1 h1
      simp only [Function.update_self, htail a] at ha h2
      change tupleCode pi r (fun i => v (xs i)) ∈ U slot; rwa [← ha]
    · let a := tupleCode pi r (fun i => v (xs i))
      refine ⟨a, ?_, ?_⟩
      · refine (eval_tuplePairChain pi U r xs off (off + 1) hxs
          (by omega) (Function.update v off a)).2 ?_
        simp only [Function.update_self, htail a]; rfl
      · change Function.update v off a off ∈ U slot; rw [Function.update_self]; exact h

private def encEnv {M : Type} (pi : M → M → M) :
    {ctx : List ℕ} → RelEnv M ctx → Fin ctx.length → Set M
  | [], _, i => Fin.elim0 i
  | r :: _, (S, env), i => Fin.cases (encodeRel pi r S) (encEnv pi env) i

private theorem decode_encodeRelEnv {M : Type} [Nonempty M] {pi : M → M → M}
    (hinj : ∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    ∀ {ctx : List ℕ} (env : RelEnv M ctx) (j : Fin ctx.length),
      decodeRel pi (ctx.get j) (encEnv pi env j) = env.get j
  | r :: _, (S, _), ⟨0, _⟩ => decodeRel_encodeRel hinj r S
  | _ :: _, (_, env), ⟨j + 1, h⟩ =>
    decode_encodeRelEnv hinj env ⟨j, Nat.lt_of_succ_lt_succ h⟩

private def emptyTermVar {m : ℕ} : FirstOrder.Language.empty.Term (Fin m) → Fin m
  | .var i => i
  | .func f _ => Empty.elim f

private theorem emptyTermVar_realize {M : Type} {m : ℕ} (v : Fin m → M)
    (t : FirstOrder.Language.empty.Term (Fin m)) :
    @FirstOrder.Language.Term.realize FirstOrder.Language.empty M (emptyStruct M) _ v t =
      v (emptyTermVar t) := by
  cases t with
  | var _ => rfl
  | func f _ => exact Empty.elim f

private def compFO :
    {ctx : List ℕ} → {m : ℕ} → SOFormula FirstOrder.Language.empty ctx m → PForm ctx.length
  | _, _, .falsum => .falsum
  | _, m, .equal t₁ t₂ => .eq (m - 1 - (emptyTermVar t₁).1) (m - 1 - (emptyTermVar t₂).1)
  | _, _, .rel R _ => Empty.elim R
  | _, m, .relVar j ts => tupleMemPForm j _ (fun i => m - 1 - (emptyTermVar (ts i)).1)
  | _, _, .imp φ ψ => (compFO φ).imp (compFO ψ)
  | _, m, .allFO φ => (compFO φ).all m
  | _, _, .allSO _ _ => .falsum
  | _, _, .exSO _ _ => .falsum

private theorem eval_compileFOEmpty {M : Type} [Nonempty M] {pi : M → M → M}
    (hinj : ∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    ∀ {ctx : List ℕ} {m : ℕ} (φ : SOFormula FirstOrder.Language.empty ctx m),
      φ.IsFirstOrder → ∀ (env : RelEnv M ctx) (w : ℕ → M),
        (compFO φ).eval pi (encEnv pi env) w ↔
          @SOFormula.Realize FirstOrder.Language.empty M (emptyStruct M) _ _ φ env
            (fun i : Fin m => w (m - 1 - i.1))
  | _, _, .falsum, _, _, _ => PForm.eval_falsum _ _ _
  | _, _, .equal t₁ t₂, _, _, w => by
    let _ : FirstOrder.Language.empty.Structure M := emptyStruct M
    simp only [compFO, PForm.eval, SOFormula.Realize, emptyTermVar_realize]
  | _, _, .rel R _, _, _, _ => Empty.elim R
  | _, m, .relVar j ts, _, env, w => by
    let _ : FirstOrder.Language.empty.Structure M := emptyStruct M
    simp only [compFO, SOFormula.Realize, emptyTermVar_realize]
    rw [eval_tupleMemPForm, decode_encodeRelEnv hinj env j]
  | _, _, .imp φ ψ, h, env, w =>
    (PForm.eval_imp _ _ _ _ w).trans
      (imp_congr (eval_compileFOEmpty hinj φ h.1 env w) (eval_compileFOEmpty hinj ψ h.2 env w))
  | _, m, .allFO φ, h, env, w =>
    (PForm.eval_all _ _ m _ w).trans (forall_congr' fun a =>
      (eval_compileFOEmpty hinj φ h env (Function.update w m a)).trans (by
        have hv : (fun i : Fin (m + 1) => Function.update w m a (m + 1 - 1 - i.1)) =
            Fin.cons a (fun j : Fin m => w (m - 1 - j.1)) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Function.update_self,
              Fin.cons_zero]
          · have hsub : m + 1 - 1 - j.succ.1 = m - 1 - j.1 := by
              change m - (j.1 + 1) = m - 1 - j.1; omega
            have hne : m - 1 - j.1 ≠ m := by have := j.2; omega
            simp only [hsub, Function.update_of_ne hne, Fin.cons_succ]
        rw [hv]))
  | _, _, .allSO _ _, h, _, _ => False.elim h
  | _, _, .exSO _ _, h, _, _ => False.elim h

private theorem tupleCode_surjective {M : Type} {pi : M → M → M}
    (hsurj : ∀ z : M, ∃ a b : M, pi a b = z) :
    ∀ (r : ℕ) (z : M), ∃ f : Fin (r + 1) → M, tupleCode pi r f = z
  | 0, z => ⟨![z], rfl⟩
  | r + 1, z => by
    obtain ⟨a, b, rfl⟩ := hsurj z
    obtain ⟨g, rfl⟩ := tupleCode_surjective hsurj r b
    refine ⟨Fin.cons a g, ?_⟩
    exact congrArg (fun h => pi a (tupleCode pi r h)) (funext fun _ => rfl)

private theorem encodeRel_decodeRel_succ {M : Type} {pi : M → M → M}
    (hsurj : ∀ z : M, ∃ a b : M, pi a b = z) (r : ℕ) (V : Set M) :
    encodeRel pi (r + 1) (decodeRel pi (r + 1) V) = V := by
  ext z
  refine ⟨fun ⟨_, hf, heq⟩ => heq ▸ hf, fun hz => ?_⟩
  obtain ⟨f, rfl⟩ := tupleCode_surjective hsurj r z
  exact ⟨f, hz, rfl⟩

private def normalizeZeroSlot {k : ℕ} (slot : Fin k) (p : PForm k) : PForm k :=
  p.substMemAux p.varBound fun t x off =>
    if t = slot then .ex off (.mem slot off) else .mem t x

private theorem eval_normalizeZeroSlot {k : ℕ} {M : Type} [Nonempty M] (pi : M → M → M)
    (slot : Fin k) (p : PForm k) (U : Fin k → Set M) (v : ℕ → M) :
    (normalizeZeroSlot slot p).eval pi U v ↔
      p.eval pi (Function.update U slot (encodeRel pi 0 (decodeRel pi 0 (U slot)))) v := by
  refine PForm.eval_substMemAux pi U _ p.varBound _ (fun t x _ w => ?_) p le_rfl v
  by_cases ht : t = slot
  · subst ht; rw [if_pos rfl]
    change (∃ a : M, Function.update w p.varBound a p.varBound ∈ U t) ↔
      w x ∈ Function.update U t (encodeRel pi 0 (decodeRel pi 0 (U t))) t
    simp only [Function.update_self]; exact Iff.rfl
  · rw [if_neg ht]; change w x ∈ U t ↔ w x ∈ Function.update U slot _ t
    rw [Function.update_of_ne ht]

private def absorbCtxSlot (r : ℕ) {n c : ℕ} (p : PForm (n + 1 + (c + 1))) : PForm (n + 1 + c) :=
  let p0 : PForm (n + 1 + (c + 1)) :=
    match r with
    | 0 => normalizeZeroSlot ⟨n + 1, by omega⟩ p
    | _ + 1 => p
  let swapped : PForm (n + 1 + c + 1) := p0.mapMem fun i =>
    if _ : i.1 = 0 then ⟨0, by omega⟩
    else if _ : i.1 < n + 1 then ⟨i.1 + 1, by omega⟩
    else if _ : i.1 = n + 1 then ⟨1, by omega⟩
    else ⟨i.1, by omega⟩
  compressAt ⟨0, by omega⟩ swapped

private theorem eval_absorbCtxSlot {M : Type} [Nonempty M] [Nontrivial M] {pi : M → M → M}
    (hinj : ∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (hsurj : ∀ z : M, ∃ a b : M, pi a b = z)
    (b : Bool) (r : ℕ) {n : ℕ} {ctx : List ℕ} (p : PForm (n + 1 + (r :: ctx).length))
    (env : RelEnv M ctx) (w : ℕ → M) :
    evalAlt b (n + 1)
      (fun H => (absorbCtxSlot r p).eval pi (joinEnv H (encEnv pi env)) w) ↔
      if b then
        ∃ S : Set (Fin r → M), evalAlt true (n + 1)
          (fun H => p.eval pi (joinEnv H (encEnv (ctx := r :: ctx) pi (S, env))) w)
      else
        ∀ S : Set (Fin r → M), evalAlt false (n + 1)
          (fun H => p.eval pi (joinEnv H (encEnv (ctx := r :: ctx) pi (S, env))) w) := by
  have hinner : ∀ (U : Set M) (rest : Fin n → Set M),
      (absorbCtxSlot r p).eval pi (joinEnv (Fin.cons U rest) (encEnv pi env)) w ↔
        p.eval pi (joinEnv (Fin.cons (diagFst pi U) rest)
          (encEnv (ctx := r :: ctx) pi (decodeRel pi r (diagSnd pi U), env))) w := fun U rest => by
    have hrl : (r :: ctx).length = ctx.length + 1 := rfl
    have hsw : ∀ q : PForm (n + 1 + (r :: ctx).length),
        (compressAt ⟨0, by omega⟩ (q.mapMem fun i : Fin (n + 1 + (r :: ctx).length) =>
          (if _ : i.1 = 0 then ⟨0, by omega⟩
           else if _ : i.1 < n + 1 then ⟨i.1 + 1, by omega⟩
           else if _ : i.1 = n + 1 then ⟨1, by omega⟩
           else ⟨i.1, by omega⟩ : Fin (n + 1 + ctx.length + 1)))).eval pi
          (joinEnv (Fin.cons U rest) (encEnv pi env)) w ↔
        q.eval pi (joinEnv (Fin.cons (diagFst pi U) rest)
          (Fin.cons (diagSnd pi U) (encEnv pi env))) w := fun q => by
      rw [eval_compressAt, PForm.eval_mapMem]
      refine Iff.of_eq (congrArg (fun E => q.eval pi E w) (funext fun i => ?_))
      change expandEnvAt pi ⟨0, by omega⟩ (joinEnv (Fin.cons U rest) (encEnv pi env)) _ =
        joinEnv (Fin.cons (diagFst pi U) rest) (Fin.cons (diagSnd pi U) (encEnv pi env)) i
      have hi2 : i.1 < n + 1 + (ctx.length + 1) := i.2
      by_cases h0 : i.1 = 0
      · simp only [dif_pos h0]
        change diagFst pi (joinEnv (Fin.cons U rest) _ ⟨0, by omega⟩) = _
        simp only [joinEnv_cons, h0, ↓reduceDIte]
      · by_cases h1 : i.1 < n + 1
        · simp only [dif_neg h0, dif_pos h1]; dsimp only [expandEnvAt]
          rw [dif_neg (Nat.not_lt_zero _), if_neg (by omega : ¬ i.1 + 1 = 0),
            if_neg (by omega : ¬ i.1 + 1 = 1)]
          change joinEnv (Fin.cons U rest) _ ⟨i.1, by omega⟩ = _
          simp only [joinEnv_cons, h0, ↓reduceDIte]
          dsimp only [joinEnv]
          simp only [dif_pos (by omega : i.1 - 1 < n)]
        · by_cases h2 : i.1 = n + 1
          · simp only [dif_neg h0, dif_neg h1, dif_pos h2]
            change diagSnd pi (joinEnv (Fin.cons U rest) _ ⟨0, by omega⟩) = _
            simp only [joinEnv_cons, h0, ↓reduceDIte]
            dsimp only [joinEnv]; simp only [dif_neg (by omega : ¬ i.1 - 1 < n)]
            have hf0 : (⟨i.1 - 1 - n, by omega⟩ : Fin (ctx.length + 1)) = 0 :=
              Fin.ext (by change i.1 - 1 - n = 0; omega)
            rw [hf0, Fin.cons_zero]
          · simp only [dif_neg h0, dif_neg h1, dif_neg h2]; dsimp only [expandEnvAt]
            rw [dif_neg (Nat.not_lt_zero _), if_neg (by omega : ¬ i.1 = 0),
              if_neg (by omega : ¬ i.1 = 1)]
            simp only [joinEnv_cons, show ¬ i.1 - 1 = 0 by omega, h0, ↓reduceDIte]
            dsimp only [joinEnv]
            simp only [dif_neg (by omega : ¬ i.1 - 1 - 1 < n), dif_neg (by omega : ¬ i.1 - 1 < n)]
            have hfk : (⟨i.1 - 1 - n, by omega⟩ : Fin (ctx.length + 1)) =
                (⟨i.1 - 1 - 1 - n, by omega⟩ : Fin ctx.length).succ :=
              Fin.ext (by change i.1 - 1 - n = i.1 - 1 - 1 - n + 1; omega)
            rw [hfk, Fin.cons_succ]
    cases r with
    | zero =>
      have hn1 : n + 1 < n + 1 + (0 :: ctx).length :=
        Nat.lt_add_of_pos_right (Nat.succ_pos ctx.length)
      refine (hsw _).trans ((eval_normalizeZeroSlot pi ⟨n + 1, hn1⟩ p _ w).trans ?_)
      refine Iff.of_eq (congrArg (fun E => p.eval pi E w) (funext fun i => ?_))
      have hi2 : i.1 < n + 1 + (ctx.length + 1) := i.2
      by_cases hi : i = ⟨n + 1, hn1⟩
      · subst hi
        simp only [Function.update_self, joinEnv, show ¬ n + 1 < n + 1 by omega, ↓reduceDIte,
          Nat.sub_self]
        rfl
      · have hne : i.1 ≠ n + 1 := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi]; dsimp only [joinEnv]
        by_cases hlt : i.1 < n + 1
        · simp only [dif_pos hlt]
        · simp only [dif_neg hlt]
          have hfk : (⟨i.1 - (n + 1), by omega⟩ : Fin (ctx.length + 1)) =
              (⟨i.1 - (n + 1) - 1, by omega⟩ : Fin ctx.length).succ :=
            Fin.ext (by change i.1 - (n + 1) = i.1 - (n + 1) - 1 + 1; omega)
          rw [hfk]
          rfl
    | succ r' =>
      refine (hsw p).trans ?_
      change p.eval pi (joinEnv _ (Fin.cons (diagSnd pi U) _)) w ↔
        p.eval pi (joinEnv _ (Fin.cons (encodeRel pi (r' + 1)
          (decodeRel pi (r' + 1) (diagSnd pi U))) _)) w
      rw [encodeRel_decodeRel_succ hsurj r' (diagSnd pi U)]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, evalAlt]
    refine ⟨fun hall S U₁ => ?_, fun hall U =>
      (evalAlt_congr true n (hinner U)).2 (hall (decodeRel pi r (diagSnd pi U)) (diagFst pi U))⟩
    have h := (evalAlt_congr true n (hinner (diagPack pi U₁ (encodeRel pi r S)))).1
      (hall (diagPack pi U₁ (encodeRel pi r S)))
    rwa [diagFst_pack hinj, diagSnd_pack hinj, decodeRel_encodeRel hinj] at h
  · simp only [↓reduceIte, evalAlt]
    refine ⟨fun ⟨U, hU⟩ => ⟨decodeRel pi r (diagSnd pi U), diagFst pi U,
        (evalAlt_congr false n (hinner U)).1 hU⟩,
      fun ⟨S, U₁, hU₁⟩ => ⟨diagPack pi U₁ (encodeRel pi r S),
        (evalAlt_congr false n (hinner _)).2 (by
          rwa [diagFst_pack hinj, diagSnd_pack hinj, decodeRel_encodeRel hinj])⟩⟩

private noncomputable def compGF :
    (n : ℕ) → (b : Bool) → {ctx : List ℕ} → {m : ℕ} →
      (φ : SOFormula FirstOrder.Language.empty ctx m) → PForm (n + 1 + ctx.length)
  | 0, b, ctx, m, φ =>
      match φ with
      | .falsum => PForm.falsum
      | .equal t₁ t₂ =>
          bumpPForm ((compFO (.equal t₁ t₂)).mapMem fun i : Fin ctx.length =>
            ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.zero_add ctx.length).symm⟩)
      | .rel R _ => Empty.elim R
      | .relVar j ts =>
          bumpPForm ((compFO (.relVar j ts)).mapMem fun i : Fin ctx.length =>
            ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.zero_add ctx.length).symm⟩)
      | .imp ψ χ => disjAltPForm 1 (compGF 0 (!b) ψ).neg (compGF 0 b χ)
      | .allFO ψ => allFOAltPForm 1 b m (compGF 0 b ψ)
      | .exSO r ψ =>
          match b with
          | true => absorbCtxSlot r (compGF 0 true ψ)
          | false => PForm.falsum
      | .allSO r ψ =>
          match b with
          | false => absorbCtxSlot r (compGF 0 false ψ)
          | true => PForm.falsum
  | n + 1, b, _, m, φ =>
      @ite _ (φ.IsGenHierarchy (n + 1) (!b)) (Classical.propDecidable _)
        (bumpPForm (compGF n (!b) φ))
        (match φ with
          | .falsum | .equal _ _ | .rel _ _ | .relVar _ _ => PForm.falsum
          | .imp ψ χ =>
              disjAltPForm (n + 2) (compGF (n + 1) (!b) ψ).neg
                (compGF (n + 1) b χ)
          | .allFO ψ => allFOAltPForm (n + 2) b m (compGF (n + 1) b ψ)
          | .exSO r ψ =>
              match b with
              | true => absorbCtxSlot r (compGF (n + 1) true ψ)
              | false => PForm.falsum
          | .allSO r ψ =>
              match b with
              | false => absorbCtxSlot r (compGF (n + 1) false ψ)
              | true => PForm.falsum)

private theorem evalAlt_not_false {M : Type} :
    ∀ (k : ℕ) (b : Bool), ¬ evalAlt b k (fun _ : Fin k → Set M => False)
  | 0, _ => id
  | k + 1, false => fun h => evalAlt_not_false k true (h ∅)
  | k + 1, true => fun ⟨_, h⟩ => evalAlt_not_false k false h

private theorem evalAlt_falsum {M : Type} (pi : M → M → M) (w : ℕ → M) (k : ℕ) (b : Bool)
    {c : ℕ} (tail : Fin c → Set M) :
    ¬ evalAlt b k (fun H => (PForm.falsum : PForm (k + c)).eval pi (joinEnv H tail) w) :=
  fun h => evalAlt_not_false k b ((evalAlt_congr b k fun _ => PForm.eval_falsum _ _ _).1 h)

private theorem update_rev_vec {M : Type} (w : ℕ → M) (m : ℕ) (a : M) :
    (fun i : Fin (m + 1) => Function.update w m a (m + 1 - 1 - i.1)) =
      Fin.cons a (fun j : Fin m => w (m - 1 - j.1)) := funext fun i =>
  Fin.cases (by simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
      Function.update_self, Fin.cons_zero])
    (fun j => by
      have hsub : m + 1 - 1 - j.succ.1 = m - 1 - j.1 := by
        change m - (j.1 + 1) = m - 1 - j.1; omega
      have hne : m - 1 - j.1 ≠ m := by have := j.2; omega
      simp only [hsub, Function.update_of_ne hne, Fin.cons_succ]) i

private theorem compileGenForm_pos (n : ℕ) (b : Bool) {ctx : List ℕ} {m : ℕ}
    (φ : SOFormula FirstOrder.Language.empty ctx m) (h : φ.IsGenHierarchy (n + 1) (!b)) :
    compGF (n + 1) b φ = bumpPForm (compGF n (!b) φ) := by
  conv_lhs => unfold compGF
  exact if_pos h

private theorem eval_compileGenForm :
    ∀ (n : ℕ) {b : Bool} {ctx : List ℕ} {m : ℕ}
      (φ : SOFormula FirstOrder.Language.empty ctx m),
      φ.IsGenHierarchy (n + 1) b →
      ∀ (M : Type) [Nonempty M] [Nontrivial M] (pi : M → M → M),
        (∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) →
        (∀ z : M, ∃ a b : M, pi a b = z) →
        ∀ (env : RelEnv M ctx) (w : ℕ → M),
          evalAlt b (n + 1)
            (fun H => (compGF n b φ).eval pi (joinEnv H (encEnv pi env)) w) ↔
            @SOFormula.Realize FirstOrder.Language.empty M (emptyStruct M) _ _ φ env
              (fun i : Fin m => w (m - 1 - i.1))
  | 0, _, _, _, _, hφ, M, _, _, pi, hinj, hsurj => by
    have hfo0 : ∀ {b' : Bool} {ctx' : List ℕ} {m' : ℕ}
        (ψ : SOFormula FirstOrder.Language.empty ctx' m'), ψ.IsFirstOrder →
        ∀ (env' : RelEnv M ctx') (w' : ℕ → M),
          evalAlt b' 1 (fun H => (compGF 0 b' ψ).eval pi
            (joinEnv H (encEnv pi env')) w') ↔
          @SOFormula.Realize FirstOrder.Language.empty M (emptyStruct M) _ _ ψ env'
            (fun i : Fin m' => w' (m' - 1 - i.1)) := by
      intro b' ctx' m' ψ hψ
      induction ψ generalizing b' with
      | falsum =>
        intro env' w'; rw [compGF]
        exact ⟨fun h => evalAlt_falsum pi w' 1 b' (encEnv pi env') h, False.elim⟩
      | @equal ctx' _ t₁ t₂ =>
        intro env' w'; rw [compGF]
        refine (eval_bumpPForm pi _ b' _ w').trans ?_
        change ((compFO _).mapMem _).eval pi (joinEnv Fin.elim0 _) w' ↔ _
        rw [PForm.eval_mapMem]
        have he : joinEnv Fin.elim0 (encEnv pi env') ∘
            (fun i : Fin ctx'.length =>
              (⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.zero_add ctx'.length).symm⟩ :
                Fin (0 + ctx'.length))) = encEnv pi env' :=
          funext fun i => by
            dsimp only [Function.comp_apply, joinEnv]; exact dif_neg (Nat.not_lt_zero i.1)
        rw [he]; exact eval_compileFOEmpty hinj (.equal t₁ t₂) hψ env' w'
      | rel R _ => exact False.elim (Empty.elim R)
      | @relVar ctx' _ j ts =>
        intro env' w'; rw [compGF]
        refine (eval_bumpPForm pi _ b' _ w').trans ?_
        change ((compFO _).mapMem _).eval pi (joinEnv Fin.elim0 _) w' ↔ _
        rw [PForm.eval_mapMem]
        have he : joinEnv Fin.elim0 (encEnv pi env') ∘
            (fun i : Fin ctx'.length =>
              (⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.zero_add ctx'.length).symm⟩ :
                Fin (0 + ctx'.length))) = encEnv pi env' :=
          funext fun i => by
            dsimp only [Function.comp_apply, joinEnv]; exact dif_neg (Nat.not_lt_zero i.1)
        rw [he]; exact eval_compileFOEmpty hinj (.relVar j ts) trivial env' w'
      | imp a c iha ihc =>
        intro env' w'; rw [compGF]
        refine (eval_disjAltPForm hinj 1 b' _ _ _ w').trans ?_
        have hn := evalAlt_neg (!b') 1
          (fun H => (compGF 0 (!b') a).eval pi (joinEnv H (encEnv pi env')) w')
        simp only [Bool.not_not] at hn
        exact (or_congr (hn.trans (not_congr (iha hψ.1 env' w')))
          (ihc hψ.2 env' w')).trans imp_iff_not_or.symm
      | allFO a iha =>
        intro env' w'; rw [compGF]
        refine (eval_allFOAltPForm hinj 1 b' _ _ _ w').trans (forall_congr' fun d => ?_)
        exact (iha hψ env' (Function.update w' _ d)).trans (by rw [update_rev_vec])
      | allSO _ _ => exact False.elim hψ
      | exSO _ _ => exact False.elim hψ
    induction hφ with
    | base hprev => intro env w; exact hfo0 _ hprev env w
    | @falsum b' _ _ =>
      intro env w; rw [compGF]
      exact ⟨fun h => evalAlt_falsum pi w 1 b' (encEnv pi env) h, False.elim⟩
    | @imp b' _ _ a _ _ _ ih₁ ih₂ =>
      intro env w; rw [compGF]
      refine (eval_disjAltPForm hinj 1 b' _ _ _ w).trans ?_
      have hn := evalAlt_neg (!b') 1
        (fun H => (compGF 0 (!b') a).eval pi (joinEnv H (encEnv pi env)) w)
      simp only [Bool.not_not] at hn
      exact (or_congr (hn.trans (not_congr (ih₁ env w))) (ih₂ env w)).trans imp_iff_not_or.symm
    | @allFO b' _ m' _ _ ih =>
      intro env w; rw [compGF]
      refine (eval_allFOAltPForm hinj 1 b' m' _ _ w).trans (forall_congr' fun d => ?_)
      exact (ih env (Function.update w m' d)).trans (by rw [update_rev_vec])
    | exSO r _ ih =>
      intro env w; rw [compGF]
      exact (eval_absorbCtxSlot hinj hsurj true r _ env w).trans
        (exists_congr fun S => ih (S, env) w)
    | allSO r _ ih =>
      intro env w; rw [compGF]
      exact (eval_absorbCtxSlot hinj hsurj false r _ env w).trans
        (forall_congr' fun S => ih (S, env) w)
  | n + 1, _, _, _, _, hφ, M, _, _, pi, hinj, hsurj => by
    induction hφ with
    | @base b' _ _ ψ hprev =>
      intro env w; refine (evalAlt_congr b' (n + 2) fun H => by
        rw [compileGenForm_pos n b' ψ hprev]).trans ?_
      exact (eval_bumpPForm pi _ b' _ w).trans
        (eval_compileGenForm n ψ hprev M pi hinj hsurj env w)
    | @falsum b' ctx' m' =>
      intro env w
      by_cases hb : (SOFormula.falsum : SOFormula FirstOrder.Language.empty ctx' m').IsGenHierarchy
          (n + 1) (!b')
      · refine (evalAlt_congr _ (n + 2) fun H => by rw [compileGenForm_pos n b' _ hb]).trans ?_
        exact (eval_bumpPForm pi _ b' _ w).trans
          (eval_compileGenForm n .falsum hb M pi hinj hsurj env w)
      · refine (evalAlt_congr _ (n + 2) fun H => by
          conv_lhs => arg 3; unfold compGF; rw [if_neg hb]).trans ?_
        exact ⟨fun h => evalAlt_falsum pi w (n + 2) b' _ h, False.elim⟩
    | @imp b' _ _ a c _ _ ih₁ ih₂ =>
      intro env w
      by_cases hb : (SOFormula.imp a c).IsGenHierarchy (n + 1) (!b')
      · refine (evalAlt_congr _ (n + 2) fun H => by rw [compileGenForm_pos n b' _ hb]).trans ?_
        exact (eval_bumpPForm pi _ b' _ w).trans
          (eval_compileGenForm n (.imp a c) hb M pi hinj hsurj env w)
      · refine (evalAlt_congr _ (n + 2) fun H => by
          conv_lhs => arg 3; unfold compGF; rw [if_neg hb]).trans ?_
        refine (eval_disjAltPForm hinj (n + 2) b' _ _ _ w).trans ?_
        have hn := evalAlt_neg (!b') (n + 2)
          (fun H => (compGF (n + 1) (!b') a).eval pi (joinEnv H (encEnv pi env)) w)
        simp only [Bool.not_not] at hn
        exact (or_congr (hn.trans (not_congr (ih₁ env w))) (ih₂ env w)).trans imp_iff_not_or.symm
    | @allFO b' _ m' a _ ih =>
      intro env w
      by_cases hb : (SOFormula.allFO a).IsGenHierarchy (n + 1) (!b')
      · refine (evalAlt_congr _ (n + 2) fun H => by rw [compileGenForm_pos n b' _ hb]).trans ?_
        exact (eval_bumpPForm pi _ b' _ w).trans
          (eval_compileGenForm n (.allFO a) hb M pi hinj hsurj env w)
      · refine (evalAlt_congr _ (n + 2) fun H => by
          conv_lhs => arg 3; unfold compGF; rw [if_neg hb]).trans ?_
        refine (eval_allFOAltPForm hinj (n + 2) b' m' _ _ w).trans (forall_congr' fun d => ?_)
        exact (ih env (Function.update w m' d)).trans (by rw [update_rev_vec])
    | @exSO _ _ r a _ ih =>
      intro env w
      by_cases hb : (SOFormula.exSO r a).IsGenHierarchy (n + 1) (!true)
      · refine (evalAlt_congr _ (n + 2) fun H => by rw [compileGenForm_pos n true _ hb]).trans ?_
        exact (eval_bumpPForm pi _ true _ w).trans
          (eval_compileGenForm n (.exSO r a) hb M pi hinj hsurj env w)
      · refine (evalAlt_congr _ (n + 2) fun H => by
          conv_lhs => arg 3; unfold compGF; rw [if_neg hb]).trans ?_
        exact (eval_absorbCtxSlot hinj hsurj true r _ env w).trans
          (exists_congr fun S => ih (S, env) w)
    | @allSO _ _ r a _ ih =>
      intro env w
      by_cases hb : (SOFormula.allSO r a).IsGenHierarchy (n + 1) (!false)
      · refine (evalAlt_congr _ (n + 2) fun H => by rw [compileGenForm_pos n false _ hb]).trans ?_
        exact (eval_bumpPForm pi _ false _ w).trans
          (eval_compileGenForm n (.allSO r a) hb M pi hinj hsurj env w)
      · refine (evalAlt_congr _ (n + 2) fun H => by
          conv_lhs => arg 3; unfold compGF; rw [if_neg hb]).trans ?_
        exact (eval_absorbCtxSlot hinj hsurj false r _ env w).trans
          (forall_congr' fun S => ih (S, env) w)

private noncomputable def compileGenStep (n : ℕ) {b : Bool} {ctx : List ℕ} {m : ℕ}
    (φ : SOFormula FirstOrder.Language.empty ctx m) (hφ : φ.IsGenHierarchy (n + 1) b) :
    {p : PForm (n + 1 + ctx.length) //
      ∀ (M : Type) [Nonempty M] [Nontrivial M] (pi : M → M → M),
        (∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) →
        (∀ z : M, ∃ a b : M, pi a b = z) →
        ∀ (env : RelEnv M ctx) (w : ℕ → M),
          evalAlt b (n + 1) (fun H => p.eval pi (joinEnv H (encEnv pi env)) w) ↔
            @SOFormula.Realize FirstOrder.Language.empty M (emptyStruct M) _ _ φ env
              (fun i : Fin m => w (m - 1 - i.1))} :=
  ⟨compGF n b φ, eval_compileGenForm n φ hφ⟩

private def PForm.code {k : ℕ} : PForm k → ℕ
  | .eq x y => cPair 0 (cPair x y)
  | .mem t x => cPair 1 (cPair t.1 x)
  | .pair x y z => cPair 2 (cPair x (cPair y z))
  | .neg p => cPair 3 p.code
  | .conj p q => cPair 4 (cPair p.code q.code)
  | .ex x p => cPair 5 (cPair x p.code)

private structure PData (M : Type) where
  pi : M → M → M
  idx : M → ℕ → M
  pi_inj : ∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂
  pi_surj : ∀ z : M, ∃ a b : M, pi a b = z
  idx_zero : ∀ a b : M, idx (pi a b) 0 = a
  idx_succ : ∀ a b : M, ∀ i : ℕ, idx (pi a b) (i + 1) = idx b i

private noncomputable def mkPairingData (M : Type) [Infinite M] : PData M := by
  have hmul : Cardinal.mk (M × M) = Cardinal.mk M :=
    Cardinal.mul_eq_self (Cardinal.infinite_iff.1 inferInstance)
  let e : M × M ≃ M := Classical.choice (Cardinal.eq.1 hmul)
  let idx : M → ℕ → M := fun s i =>
    Nat.rec (fun z => (e.symm z).1) (fun _ rec z => rec (e.symm z).2) i s
  refine
    { pi := fun a b => e (a, b)
      idx := idx
      pi_inj := fun a₁ b₁ a₂ b₂ h => Prod.mk.inj (e.injective h)
      pi_surj := fun z => ⟨(e.symm z).1, (e.symm z).2, e.apply_symm_apply z⟩
      idx_zero := fun a b => by
        change (e.symm (e (a, b))).1 = a
        rw [e.symm_apply_apply]
      idx_succ := fun a b i => by dsimp only [idx]; rw [e.symm_apply_apply] }

private theorem PData.exists_update {M : Type} (P : PData M) :
    ∀ (i : ℕ) (s a : M), ∃ s' : M, P.idx s' = Function.update (P.idx s) i a
  | 0, s, a => by
    obtain ⟨a₀, b₀, rfl⟩ := P.pi_surj s
    refine ⟨P.pi a b₀, funext fun j => ?_⟩
    cases j with
    | zero => rw [P.idx_zero, Function.update_self]
    | succ j => rw [P.idx_succ, Function.update_of_ne (Nat.succ_ne_zero j), P.idx_succ]
  | i + 1, s, a => by
    obtain ⟨a₀, b₀, rfl⟩ := P.pi_surj s
    obtain ⟨b', hb'⟩ := P.exists_update i b₀ a
    refine ⟨P.pi a₀ b', funext fun j => ?_⟩
    cases j with
    | zero =>
      rw [P.idx_zero, Function.update_of_ne (Nat.succ_ne_zero i).symm, P.idx_zero]
    | succ j =>
      rw [P.idx_succ, hb']
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]
      · have hne : j + 1 ≠ i + 1 := fun h => hji (Nat.succ.inj h)
        rw [Function.update_of_ne hji, Function.update_of_ne hne, P.idx_succ]

private def tClause {M : Type} (k : ℕ) (P : PData M) (U : Fin k → Set M)
    (sat : ℕ → M → Prop) (f : ℕ) (s : M) : Prop :=
  (∃ x y : ℕ, f = cPair 0 (cPair x y) ∧ P.idx s x = P.idx s y) ∨
  (∃ (t : Fin k) (x : ℕ), f = cPair 1 (cPair t.1 x) ∧ P.idx s x ∈ U t) ∨
  (∃ x y z : ℕ, f = cPair 2 (cPair x (cPair y z)) ∧ P.pi (P.idx s x) (P.idx s y) = P.idx s z) ∨
  (∃ g : ℕ, f = cPair 3 g ∧ ¬ sat g s) ∨
  (∃ g h : ℕ, f = cPair 4 (cPair g h) ∧ sat g s ∧ sat h s) ∨
  (∃ x g : ℕ, f = cPair 5 (cPair x g) ∧
    ∃ s' : M, (∀ j : ℕ, j ≠ x → P.idx s' j = P.idx s j) ∧ sat g s')

private def IsTTable {M : Type} (k : ℕ) (P : PData M) (U : Fin k → Set M)
    (sat : ℕ → M → Prop) : Prop :=
  ∀ (f : ℕ) (s : M), sat f s ↔ tClause k P U sat f s

private theorem tarskiClause_congr_lt {M : Type} (k : ℕ) (P : PData M) (U : Fin k → Set M)
    {sat₁ sat₂ : ℕ → M → Prop} {f : ℕ} (h : ∀ g < f, ∀ s, sat₁ g s ↔ sat₂ g s) (s : M) :
    tClause k P U sat₁ f s ↔ tClause k P U sat₂ f s := by
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr (exists_congr fun g => and_congr_right fun hf => ?_)
      (or_congr (exists_congr fun g => exists_congr fun q => and_congr_right fun hf => ?_)
        (exists_congr fun x => exists_congr fun g => and_congr_right fun hf => ?_)))))
  · have hlt : g < f := hf ▸ right_lt_cPair_of_pos (by omega) g
    exact not_congr (h g hlt s)
  · have hlt2 : q < f := hf ▸ lt_of_le_of_lt (right_le_cPair g q)
      (right_lt_cPair_of_pos (by omega) _)
    have hlt1 : g < f := hf ▸ lt_of_le_of_lt
      (by simp only [cPair]; exact Nat.le_add_left g _)
      (right_lt_cPair_of_pos (by omega) _)
    exact and_congr (h g hlt1 s) (h q hlt2 s)
  · have hlt : g < f := hf ▸ lt_of_le_of_lt (right_le_cPair x g)
      (right_lt_cPair_of_pos (by omega) _)
    exact exists_congr fun s' => and_congr_right fun _ => h g hlt s'

private def tTable {M : Type} (k : ℕ) (P : PData M) (U : Fin k → Set M) :
    ℕ → M → Prop := fun f =>
  Nat.strongRecOn f fun f ih s =>
    tClause k P U (fun g s' => if hg : g < f then ih g hg s' else False) f s

private theorem tarskiTable_isTarski {M : Type} (k : ℕ) (P : PData M) (U : Fin k → Set M) :
    IsTTable k P U (tTable k P U) := fun f s => by
  let F : (x : ℕ) → ((y : ℕ) → y < x → M → Prop) → M → Prop :=
    fun x ih s' => tClause k P U (fun g s'' => if hg : g < x then ih g hg s'' else False) x s'
  have hstep : tTable k P U f = F f (fun y _ => tTable k P U y) :=
    WellFounded.fix_eq (C := fun _ => M → Prop) Nat.lt_wfRel.wf F f
  refine (Iff.of_eq (congrFun hstep s)).trans ?_
  exact tarskiClause_congr_lt k P U
    (sat₁ := fun g s'' => if _ : g < f then tTable k P U g s'' else False)
    (fun g hg _ => Iff.of_eq (dif_pos hg)) s

private theorem tarskiTable_unique {M : Type} (k : ℕ) (P : PData M) (U : Fin k → Set M)
    {sat : ℕ → M → Prop} (hsat : IsTTable k P U sat) (f : ℕ) (s : M) :
    sat f s ↔ tTable k P U f s := by
  induction f using Nat.strongRecOn generalizing s with
  | ind f ih =>
    exact (hsat f s).trans ((tarskiClause_congr_lt k P U ih s).trans
      ((tarskiTable_isTarski k P U f s).symm))

private theorem tarskiTable_code {M : Type} (k : ℕ) (P : PData M) (U : Fin k → Set M) :
    ∀ (p : PForm k) (s : M), tTable k P U p.code s ↔ p.eval P.pi U (P.idx s)
  | .eq x y, s => by
    rw [tarskiTable_isTarski]
    simp only [PForm.code, PForm.eval, tClause]
    refine ⟨fun h => ?_, fun h => Or.inl ⟨x, y, rfl, h⟩⟩
    rcases h with ⟨x', y', he, hxy⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨_, he, _⟩ |
      ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩
    · obtain ⟨hx, hy⟩ := cPair_injective (cPair_injective he).2
      subst hx; subst hy; exact hxy
    all_goals exact False.elim (by have := (cPair_injective he).1; omega)
  | .mem t x, s => by
    rw [tarskiTable_isTarski]
    simp only [PForm.code, PForm.eval, tClause]
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inl ⟨t, x, rfl, h⟩)⟩
    rcases h with ⟨_, _, he, _⟩ | ⟨t', x', he, htx⟩ | ⟨_, _, _, he, _⟩ | ⟨_, he, _⟩ |
      ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩
    · exact False.elim (by have := (cPair_injective he).1; omega)
    · obtain ⟨ht, hx⟩ := cPair_injective (cPair_injective he).2
      have htf : t = t' := Fin.ext ht
      subst htf; subst hx; exact htx
    all_goals exact False.elim (by have := (cPair_injective he).1; omega)
  | .pair x y z, s => by
    rw [tarskiTable_isTarski]
    simp only [PForm.code, PForm.eval, tClause]
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inl ⟨x, y, z, rfl, h⟩))⟩
    rcases h with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨x', y', z', he, hp⟩ | ⟨_, he, _⟩ |
      ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩
    · exact False.elim (by have := (cPair_injective he).1; omega)
    · exact False.elim (by have := (cPair_injective he).1; omega)
    · obtain ⟨hx, hyz⟩ := cPair_injective (cPair_injective he).2
      obtain ⟨hy, hz⟩ := cPair_injective hyz
      subst hx; subst hy; subst hz; exact hp
    all_goals exact False.elim (by have := (cPair_injective he).1; omega)
  | .neg p, s => by
    rw [tarskiTable_isTarski]
    simp only [PForm.code, PForm.eval, tClause]
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inr (Or.inr (Or.inl
      ⟨p.code, rfl, fun hs => h ((tarskiTable_code k P U p s).1 hs)⟩)))⟩
    rcases h with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨g, he, hg⟩ |
      ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩
    · exact False.elim (by have := (cPair_injective he).1; omega)
    · exact False.elim (by have := (cPair_injective he).1; omega)
    · exact False.elim (by have := (cPair_injective he).1; omega)
    · cases (cPair_injective he).2
      exact fun hp => hg ((tarskiTable_code k P U p s).2 hp)
    all_goals exact False.elim (by have := (cPair_injective he).1; omega)
  | .conj p q, s => by
    rw [tarskiTable_isTarski]
    simp only [PForm.code, PForm.eval, tClause]
    refine ⟨fun h => ?_, fun ⟨hp, hq⟩ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨p.code, q.code, rfl, (tarskiTable_code k P U p s).2 hp,
        (tarskiTable_code k P U q s).2 hq⟩))))⟩
    rcases h with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨_, he, _⟩ |
      ⟨g, q', he, hg, hq'⟩ | ⟨_, _, he, _⟩
    · exact False.elim (by have := (cPair_injective he).1; omega)
    · exact False.elim (by have := (cPair_injective he).1; omega)
    · exact False.elim (by have := (cPair_injective he).1; omega)
    · exact False.elim (by have := (cPair_injective he).1; omega)
    · obtain ⟨h1, h2⟩ := cPair_injective (cPair_injective he).2
      cases h1; cases h2
      exact ⟨(tarskiTable_code k P U p s).1 hg, (tarskiTable_code k P U q s).1 hq'⟩
    · exact False.elim (by have := (cPair_injective he).1; omega)
  | .ex x p, s => by
    rw [tarskiTable_isTarski]
    simp only [PForm.code, PForm.eval, tClause]
    refine ⟨fun h => ?_, fun ⟨a, ha⟩ => ?_⟩
    · rcases h with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩ | ⟨_, he, _⟩ |
        ⟨_, _, he, _⟩ | ⟨x', g, he, s', hs', hg⟩
      · exact False.elim (by have := (cPair_injective he).1; omega)
      · exact False.elim (by have := (cPair_injective he).1; omega)
      · exact False.elim (by have := (cPair_injective he).1; omega)
      · exact False.elim (by have := (cPair_injective he).1; omega)
      · exact False.elim (by have := (cPair_injective he).1; omega)
      · obtain ⟨hx, hgc⟩ := cPair_injective (cPair_injective he).2
        cases hx; cases hgc
        have hupd : P.idx s' = Function.update (P.idx s) x (P.idx s' x) := funext fun j => by
          by_cases hj : j = x
          · subst hj; rw [Function.update_self]
          · rw [Function.update_of_ne hj, hs' j hj]
        refine ⟨P.idx s' x, ?_⟩
        rw [← hupd]
        exact (tarskiTable_code k P U p s').1 hg
    · obtain ⟨s', hs'⟩ := P.exists_update x s a
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, p.code, rfl, s',
        fun j hj => by rw [hs', Function.update_of_ne hj],
        (tarskiTable_code k P U p s').2 (by rwa [hs'])⟩))))

private def pthSet (n : ℕ) {M : Type} (P : PData M) : Set ℕ :=
  {e : ℕ | evalAlt true n (fun U => ∀ s : M, tTable n P U e s)}

private theorem freeBelow_mapMem {k₁ k₂ m : ℕ} (g : Fin k₁ → Fin k₂) {p : PForm k₁}
    (hp : p.FreeBelow m) : (p.mapMem g).FreeBelow m := fun M pi U v₁ v₂ hv =>
  (PForm.eval_mapMem pi g U p v₁).trans
    ((hp M pi (U ∘ g) v₁ v₂ hv).trans (PForm.eval_mapMem pi g U p v₂).symm)

private theorem freeBelow_skolemSlot0 {k m x : ℕ} (hx : x < m) {p : PForm (k + 1)}
    (hp : p.FreeBelow m) : (skolemSlot0 x p).FreeBelow m := fun M pi U v₁ v₂ hv => by
  have hcons : U = Fin.cons (U 0) (Fin.tail U) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [hcons, eval_skolemSlot0, eval_skolemSlot0, hv x hx]
  exact hp M pi _ v₁ v₂ hv

private theorem freeBelow_allFOAlt :
    ∀ (k : ℕ) (b : Bool) {c m : ℕ} {p : PForm (k + c)},
      p.FreeBelow (m + 1) → (allFOAltPForm k b m p).FreeBelow m
  | 0, _, _, m, p, hp => fun M pi U v₁ v₂ hv =>
    (PForm.eval_all pi U m p v₁).trans ((forall_congr' fun a =>
      hp M pi U _ _ fun x hx => by
        by_cases hxm : x = m
        · subst hxm; simp only [Function.update_self]
        · simp only [Function.update_of_ne hxm]; exact hv x (by omega)).trans
      (PForm.eval_all pi U m p v₂).symm)
  | k + 1, false, _, m, p, hp =>
    freeBelow_mapMem _ (freeBelow_allFOAlt k true (freeBelow_mapMem _ hp))
  | k + 1, true, _, m, p, hp =>
    freeBelow_mapMem _ (freeBelow_allFOAlt k false
      (freeBelow_mapMem _ (freeBelow_mapMem _
        (freeBelow_skolemSlot0 (Nat.lt_succ_self m) (freeBelow_mapMem _ hp)))))

private theorem genSigma1_iff_of_pthSet_eq {n : ℕ} {M N : Type} [Infinite M] [Infinite N]
    (PM : PData M) (PN : PData N)
    (heq : pthSet (n + 1) PM = pthSet (n + 1) PN)
    (φ : SOSentence FirstOrder.Language.empty) (hφ : φ.IsGenSigma1 (n + 1)) :
    @SOSentence.Realize FirstOrder.Language.empty M (emptyStruct M) φ ↔
      @SOSentence.Realize FirstOrder.Language.empty N (emptyStruct N) φ := by
  let comp := compileGenStep n φ hφ
  let p0 : PForm (n + 1 + 0) := comp.1.mapMem fun i => ⟨i.1, i.2⟩
  have closeStep : ∀ (m : ℕ) (q : PForm (n + 1 + 0)),
      q.FreeBelow m →
      (∀ (X : Type) [Infinite X] (PX : PData X) (w : ℕ → X),
        evalAlt true (n + 1) (fun H => q.eval PX.pi (joinEnv H Fin.elim0) w) ↔
          @SOSentence.Realize FirstOrder.Language.empty X (emptyStruct X) φ) →
      ∃ r : PForm (n + 1), r.FreeBelow 0 ∧
        ∀ (X : Type) [Infinite X] (PX : PData X) (w : ℕ → X),
          evalAlt true (n + 1) (fun U => r.eval PX.pi U w) ↔
            @SOSentence.Realize FirstOrder.Language.empty X (emptyStruct X) φ := by
    intro m
    induction m with
    | zero =>
      intro q hfb hq
      refine ⟨q.mapMem fun i => ⟨i.1, by omega⟩, freeBelow_mapMem _ hfb, fun X _ PX w => ?_⟩
      refine (evalAlt_congr true (n + 1) fun U => ?_).trans (hq X PX w)
      rw [PForm.eval_mapMem]
      refine Iff.of_eq (congrArg (fun E => q.eval PX.pi E w) (funext fun i => ?_))
      have hlt : i.1 < n + 1 := i.2
      exact (dif_pos hlt : joinEnv U Fin.elim0 i = U ⟨i.1, hlt⟩).symm
    | succ m ih =>
      intro q hfb hq
      refine ih (allFOAltPForm (n + 1) true m q) (freeBelow_allFOAlt (n + 1) true hfb)
        fun X _ PX w => ?_
      rw [eval_allFOAltPForm PX.pi_inj (n + 1) true m q Fin.elim0 w]
      exact ⟨fun h => (hq X PX _).1 (h (Classical.arbitrary X)),
        fun h a => (hq X PX _).2 h⟩
  obtain ⟨r, hrfb, hr⟩ := closeStep p0.varBound p0
    (fun X pi U v₁ v₂ hv => PForm.eval_congr_below pi U p0 hv)
    (fun X _ PX w => by
      have hc := comp.2 X PX.pi PX.pi_inj PX.pi_surj (empEnv X) w
      have h0 : (fun i : Fin 0 => w (0 - 1 - i.1)) = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [h0] at hc
      refine (evalAlt_congr true (n + 1) fun H => ?_).trans hc
      rw [PForm.eval_mapMem]
      refine Iff.of_eq (congrArg (fun E => comp.1.eval PX.pi E w) (funext fun i => ?_))
      have hlt : i.1 < n + 1 := i.2
      change joinEnv H Fin.elim0 ⟨i.1, hlt⟩ =
        joinEnv H (encEnv PX.pi (empEnv X)) i
      simp only [joinEnv, dif_pos hlt])
  have hlink : ∀ (X : Type) [Infinite X] (PX : PData X),
      r.code ∈ pthSet (n + 1) PX ↔
        @SOSentence.Realize FirstOrder.Language.empty X (emptyStruct X) φ := fun X _ PX => by
    have s₀ : X := Classical.arbitrary X
    exact (evalAlt_congr true (n + 1) fun U =>
      ⟨fun h => (tarskiTable_code (n + 1) PX U r s₀).1 (h s₀), fun h s =>
        (tarskiTable_code (n + 1) PX U r s).2 ((hrfb X PX.pi U (PX.idx s₀) (PX.idx s)
          fun x hx => False.elim (Nat.not_lt_zero x hx)).1 h)⟩).trans (hr X PX (PX.idx s₀))
  exact (hlink M PM).symm.trans ((Set.ext_iff.1 heq r.code).trans (hlink N PN))

/-! ## Section 9: Alternating Quantifier-Merge and Strict Prenex `Σ^1_{n+1}` Reflection -/

private def skBlk : List ℕ → List ℕ
  | [] => []
  | r :: bs => (r + 1) :: skBlk bs

private theorem skolemBlock_pos {bs : List ℕ} : ∀ r ∈ skBlk bs, 0 < r := by
  induction bs with
  | nil => intro _ h; exact False.elim (List.not_mem_nil h)
  | cons a bs ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hmem
    · exact Nat.zero_lt_succ a
    · exact ih r hmem

private def slEnv {M : Type} (i : M) :
    {bs : List ℕ} → RelEnv M (skBlk bs) → RelEnv M bs
  | [], _ => ⟨⟩
  | _ :: _, (S, env) => ({f | Fin.cons i f ∈ S}, slEnv i env)

private def bdEnv {M : Type} :
    {bs : List ℕ} → (M → RelEnv M bs) → RelEnv M (skBlk bs)
  | [], _ => ⟨⟩
  | _ :: _, F => ({g | Fin.tail g ∈ (F (g 0)).1}, bdEnv fun i => (F i).2)

private theorem sliceRelEnv_bundle {M : Type} :
    ∀ {bs : List ℕ} (F : M → RelEnv M bs) (i : M),
      slEnv i (bdEnv F) = F i
  | [], _, _ => rfl
  | _ :: _, F, i =>
    Prod.ext (Set.ext fun f => by
      change Fin.tail (@Fin.cons _ (fun _ => M) i f) ∈
        (F ((@Fin.cons _ (fun _ => M) i f) 0)).1 ↔ f ∈ (F i).1
      rfl)
      (sliceRelEnv_bundle (fun j => (F j).2) i)

private theorem sliceRelEnv_get {M : Type} (i : M) :
    ∀ (bs : List ℕ) (senv : RelEnv M (skBlk bs)) (j : Fin bs.length)
      (hsk : j.1 < (skBlk bs).length)
      (har : (skBlk bs).get ⟨j.1, hsk⟩ = bs.get j + 1)
      (f : Fin (bs.get j) → M),
      f ∈ (slEnv i senv).get j ↔
        (fun k => (@Fin.cons _ (fun _ => M) i f) (Fin.cast har k)) ∈ senv.get ⟨j.1, hsk⟩
  | _ :: _, (_, _), ⟨0, _⟩, _, _, _ => Iff.rfl
  | _ :: bs, (_, senv), ⟨j + 1, h⟩, hsk, har, f =>
    sliceRelEnv_get i bs senv ⟨j, Nat.lt_of_succ_lt_succ h⟩
      (Nat.lt_of_succ_lt_succ hsk) har f

private theorem skolemBlock_length (bs : List ℕ) : (skBlk bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons _ bs ih => exact congrArg Nat.succ ih

private def IsPBDef (hctx : List ℕ) (b : Bool) (m : ℕ)
    (Pred : ∀ {M : Type}, RelEnv M hctx → M → Prop) : Prop :=
  ∃ (blocks : List (List ℕ)),
    blocks.length = m ∧
    (∀ bs ∈ blocks, ∀ r ∈ bs, 0 < r) ∧
    ∃ (φ : NFO (bCtx blocks hctx)),
      ∀ (M : Type) (henv : RelEnv M hctx) (v : ℕ → M),
        evB b blocks
          (fun B => φ.eval (flatBEnv blocks B henv) v) ↔ Pred henv (v 0)

private def NFO.NoBindZero {ctx : List ℕ} : NFO ctx → Prop
  | .falsum => True
  | .eq _ _ => True
  | .app _ _ => True
  | .imp φ ψ => φ.NoBindZero ∧ ψ.NoBindZero
  | .all x φ => x ≠ 0 ∧ φ.NoBindZero

private def NFO.shiftAll {ctx : List ℕ} : NFO ctx → NFO ctx
  | .falsum => .falsum
  | .eq x y => .eq (x + 1) (y + 1)
  | .app j xs => .app j (fun i => xs i + 1)
  | .imp φ ψ => .imp φ.shiftAll ψ.shiftAll
  | .all x φ => .all (x + 1) φ.shiftAll

private def NFO.protectZero {ctx : List ℕ} : NFO ctx → NFO ctx
  | .falsum => .falsum
  | .eq x y => .eq (if x = 0 then 0 else x + 1) (if y = 0 then 0 else y + 1)
  | .app j xs => .app j (fun i => if xs i = 0 then 0 else xs i + 1)
  | .imp φ ψ => .imp φ.protectZero ψ.protectZero
  | .all x φ => if x = 0 then .all 1 φ.shiftAll else .all (x + 1) φ.protectZero

private theorem NFO.shiftAll_noBindZero {ctx : List ℕ} : ∀ (φ : NFO ctx), φ.shiftAll.NoBindZero
  | .falsum => trivial
  | .eq _ _ => trivial
  | .app _ _ => trivial
  | .imp φ ψ => And.intro φ.shiftAll_noBindZero ψ.shiftAll_noBindZero
  | .all x φ => And.intro (Nat.succ_ne_zero x) φ.shiftAll_noBindZero

private theorem NFO.protectZero_noBindZero {ctx : List ℕ} :
    ∀ (φ : NFO ctx), φ.protectZero.NoBindZero
  | .falsum => trivial
  | .eq _ _ => trivial
  | .app _ _ => trivial
  | .imp φ ψ => And.intro φ.protectZero_noBindZero ψ.protectZero_noBindZero
  | .all x φ => by
    dsimp only [NFO.protectZero]
    split_ifs
    · exact And.intro Nat.one_ne_zero φ.shiftAll_noBindZero
    · exact And.intro (Nat.succ_ne_zero x) φ.protectZero_noBindZero

private theorem NFO.eval_shiftAll {M : Type} {ctx : List ℕ} (env : RelEnv M ctx) :
    ∀ (φ : NFO ctx) (v : ℕ → M), φ.shiftAll.eval env v ↔ φ.eval env (fun x => v (x + 1))
  | .falsum, _ => Iff.rfl
  | .eq _ _, _ => Iff.rfl
  | .app _ _, _ => Iff.rfl
  | .imp φ ψ, v => imp_congr (NFO.eval_shiftAll env φ v) (NFO.eval_shiftAll env ψ v)
  | .all x φ, v => forall_congr' fun a =>
    (NFO.eval_shiftAll env φ (Function.update v (x + 1) a)).trans (by
      have hv : (fun y => Function.update v (x + 1) a (y + 1)) =
          Function.update (fun y => v (y + 1)) x a := funext fun y => by
        by_cases hy : y = x
        · subst hy; simp only [Function.update_self]
        · have hne : y + 1 ≠ x + 1 := fun h => hy (Nat.succ.inj h)
          simp only [Function.update_of_ne hne, Function.update_of_ne hy]
      rw [hv])

private theorem NFO.eval_protectZero {M : Type} {ctx : List ℕ} (env : RelEnv M ctx) :
    ∀ (φ : NFO ctx) (v : ℕ → M),
      φ.protectZero.eval env v ↔ φ.eval env (fun x => if x = 0 then v 0 else v (x + 1))
  | .falsum, _ => Iff.rfl
  | .eq x y, v => by
    simp only [NFO.protectZero, NFO.eval]
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp only [hx, hy, ↓reduceIte]
  | .app j xs, v => by
    change (fun i => v (if xs i = 0 then 0 else xs i + 1)) ∈ env.get j ↔
      (fun i => (if xs i = 0 then v 0 else v (xs i + 1))) ∈ env.get j
    have he : (fun i => v (if xs i = 0 then 0 else xs i + 1)) =
        fun i => if xs i = 0 then v 0 else v (xs i + 1) :=
      funext fun i => by by_cases h : xs i = 0 <;> simp only [h, ↓reduceIte]
    rw [he]
  | .imp φ ψ, v => imp_congr (NFO.eval_protectZero env φ v) (NFO.eval_protectZero env ψ v)
  | .all x φ, v => by
    simp only [NFO.protectZero]
    by_cases hx : x = 0
    · subst hx
      simp only [↓reduceIte, NFO.eval]
      refine forall_congr' fun a => (NFO.eval_shiftAll env φ _).trans ?_
      have hv : (fun y => Function.update v 1 a (y + 1)) =
          Function.update (fun y => if y = 0 then v 0 else v (y + 1)) 0 a := funext fun y => by
        cases y with
        | zero => simp only [zero_add, Function.update_self]
        | succ y =>
          simp only [Function.update_of_ne (show y + 1 + 1 ≠ 1 by omega),
            Function.update_of_ne (Nat.succ_ne_zero y), Nat.succ_ne_zero, ↓reduceIte]
      rw [hv]
    · simp only [hx, ↓reduceIte, NFO.eval]
      refine forall_congr' fun a => (NFO.eval_protectZero env φ _).trans ?_
      have hv : (fun y => if y = 0 then Function.update v (x + 1) a 0
            else Function.update v (x + 1) a (y + 1)) =
          Function.update (fun y => if y = 0 then v 0 else v (y + 1)) x a := funext fun y => by
        by_cases hy0 : y = 0
        · subst hy0
          simp only [↓reduceIte, Function.update_of_ne (Nat.succ_ne_zero x).symm,
            Function.update_of_ne (Ne.symm hx)]
        · by_cases hyx : y = x
          · subst hyx; simp only [hy0, ↓reduceIte, Function.update_self]
          · have hne : y + 1 ≠ x + 1 := fun h => hyx (Nat.succ.inj h)
            simp only [hy0, ↓reduceIte, Function.update_of_ne hne, Function.update_of_ne hyx]
      rw [hv]

private structure SliceProj (ctx₁ ctx₂ : List ℕ) where
  mapAtom : (j : Fin ctx₁.length) → (Fin (ctx₁.get j) → ℕ) → NFO ctx₂
  proj : ∀ {M : Type}, M → RelEnv M ctx₂ → RelEnv M ctx₁
  eval_map : ∀ {M : Type} (env : RelEnv M ctx₂) (v : ℕ → M) (j : Fin ctx₁.length)
      (xs : Fin (ctx₁.get j) → ℕ),
      (mapAtom j xs).eval env v ↔ (fun k => v (xs k)) ∈ (proj (v 0) env).get j

private def NFO.applySlice {c₁ c₂ : List ℕ} (sp : SliceProj c₁ c₂) : NFO c₁ → NFO c₂
  | .falsum => .falsum
  | .eq x y => .eq x y
  | .app j xs => sp.mapAtom j xs
  | .imp φ ψ => .imp (φ.applySlice sp) (ψ.applySlice sp)
  | .all x φ => .all x (φ.applySlice sp)

private theorem NFO.eval_applySlice {M : Type} {c₁ c₂ : List ℕ} (sp : SliceProj c₁ c₂)
    (env : RelEnv M c₂) :
    ∀ (φ : NFO c₁), φ.NoBindZero → ∀ v : ℕ → M,
      (φ.applySlice sp).eval env v ↔ φ.eval (sp.proj (v 0) env) v
  | .falsum, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .app j xs, _, v => sp.eval_map env v j xs
  | .imp φ ψ, h, v =>
    imp_congr (NFO.eval_applySlice sp env φ h.1 v) (NFO.eval_applySlice sp env ψ h.2 v)
  | .all x φ, ⟨hx, hφ⟩, v =>
    forall_congr' fun a =>
      (NFO.eval_applySlice sp env φ hφ (Function.update v x a)).trans (by
        rw [Function.update_of_ne (Ne.symm hx)])

private def SliceProj.ofCtxProj {c₁ c₂ : List ℕ} (p : CtxProj.{0} c₁ c₂) : SliceProj c₁ c₂ where
  mapAtom j xs := p.atom j xs
  proj _ env := p.proj env
  eval_map env v j xs := p.eval_atom j xs env v

private def SliceProj.compCtx {c₁ c₂ c₃ : List ℕ} (sp : SliceProj c₁ c₂) (p : CtxProj.{0} c₂ c₃) :
    SliceProj c₁ c₃ where
  mapAtom j xs := (sp.mapAtom j xs).liftProj p
  proj i env := sp.proj i (p.proj env)
  eval_map env v j xs := (NFO.eval_liftProj p _ env v).trans (sp.eval_map (p.proj env) v j xs)

private def SliceProj.consHead {r : ℕ} {c₁ c₂ : List ℕ} (sp : SliceProj c₁ c₂) :
    SliceProj (r :: c₁) (r :: c₂) where
  mapAtom j := Fin.cases (motive := fun j : Fin (r :: c₁).length =>
      (Fin ((r :: c₁).get j) → ℕ) → NFO (r :: c₂))
    (fun xs => .app ⟨0, Nat.zero_lt_succ _⟩ xs)
    (fun k xs' => (sp.mapAtom k xs').liftProj (CtxProj.tail.{0} r c₂)) j
  proj i env := (env.1, sp.proj i env.2)
  eval_map env v j xs := by
    cases j using Fin.cases with
    | zero => exact Iff.rfl
    | succ k => exact (NFO.eval_liftProj _ _ env v).trans (sp.eval_map env.2 v k xs)

private def SliceProj.liftRev : (bs : List ℕ) → {c₁ c₂ : List ℕ} →
    SliceProj c₁ c₂ → SliceProj (revP bs c₁) (revP bs c₂)
  | [], _, _, sp => sp
  | _ :: bs, _, _, sp => SliceProj.liftRev bs (SliceProj.consHead sp)

private theorem liftRev_proj {M : Type} (i : M) :
    ∀ (bs : List ℕ) {c₁ c₂ : List ℕ} (sp : SliceProj c₁ c₂)
      (benv : RelEnv M bs) (env : RelEnv M c₂),
      (SliceProj.liftRev bs sp).proj i (appRev bs benv env) =
        appRev bs benv (sp.proj i env)
  | [], _, _, _, ⟨⟩, _ => rfl
  | _ :: bs, _, _, sp, (S, benv), env =>
    liftRev_proj i bs (SliceProj.consHead sp) benv (S, env)

private def SliceProj.liftBlocks : (blocks : List (List ℕ)) → {c₁ c₂ : List ℕ} →
    SliceProj c₁ c₂ → SliceProj (bCtx blocks c₁) (bCtx blocks c₂)
  | [], _, _, sp => sp
  | bs :: rest, _, _, sp => SliceProj.liftBlocks rest (SliceProj.liftRev bs sp)

private theorem liftBlocks_proj {M : Type} (i : M) :
    ∀ (blocks : List (List ℕ)) {c₁ c₂ : List ℕ} (sp : SliceProj c₁ c₂)
      (B : BlocksEnv M blocks) (env : RelEnv M c₂),
      (SliceProj.liftBlocks blocks sp).proj i (flatBEnv blocks B env) =
        flatBEnv blocks B (sp.proj i env)
  | [], _, _, _, ⟨⟩, _ => rfl
  | bs :: rest, _, _, sp, (benv, renv), env => by
    change (SliceProj.liftBlocks rest (SliceProj.liftRev bs sp)).proj i
      (flatBEnv rest renv (appRev bs benv env)) = _
    rw [liftBlocks_proj i rest _ renv _, liftRev_proj i bs sp benv env]
    rfl

private def SliceProj.skolemRev (bs : List ℕ) {c₁ c₂ : List ℕ}
    (pbs : CtxProj.{0} (skBlk bs) c₂) (pbase : CtxProj.{0} c₁ c₂) :
    SliceProj (revP bs c₁) c₂ :=
  let rec go : (as : List ℕ) → {d : List ℕ} →
      CtxProj.{0} (skBlk as) c₂ → SliceProj d c₂ → SliceProj (revP as d) c₂
    | [], _, _, sd => sd
    | r :: as, d, pas, sd =>
      let pHead : CtxProj.{0} [r + 1] c₂ := (CtxProj.head.{0} (r + 1) _).comp pas
      let pTail : CtxProj.{0} (skBlk as) c₂ := (CtxProj.tail.{0} (r + 1) _).comp pas
      let sd' : SliceProj (r :: d) c₂ :=
        { mapAtom := fun j =>
            Fin.cases (motive := fun j : Fin (r :: d).length =>
              (Fin ((r :: d).get j) → ℕ) → NFO c₂)
              (fun xs => pHead.atom ⟨0, Nat.zero_lt_one⟩ (Fin.cons 0 xs))
              (fun k xs' => sd.mapAtom k xs') j
          proj := fun i env => ({f | Fin.cons i f ∈ (pHead.proj env).1}, sd.proj i env)
          eval_map := fun env v j xs => by
            cases j using Fin.cases with
            | zero =>
              refine (pHead.eval_atom ⟨0, Nat.zero_lt_one⟩ (Fin.cons 0 xs) env v).trans ?_
              let xs0 : Fin r → ℕ := xs
              have hfc : (fun m : Fin (r + 1) => v (@Fin.cons r (fun _ => ℕ) 0 xs0 m)) =
                  (@Fin.cons r (fun _ => _) (v 0) (fun m : Fin r => v (xs0 m))) :=
                funext fun m => Fin.cases rfl (fun _ => rfl) m
              change (fun m : Fin (r + 1) => v (@Fin.cons r (fun _ => ℕ) 0 xs0 m)) ∈
                (pHead.proj env).1 ↔ _
              rw [hfc]; rfl
            | succ k => exact sd.eval_map env v k xs }
      go as pTail sd'
  go bs pbs (SliceProj.ofCtxProj pbase)

private theorem skolemRev_go_proj {M : Type} (i : M) {c₂ : List ℕ} (env : RelEnv M c₂) :
    ∀ (as : List ℕ) {d : List ℕ} (pas : CtxProj.{0} (skBlk as) c₂) (sd : SliceProj d c₂),
      (SliceProj.skolemRev.go as pas sd).proj i env =
        appRev as (slEnv i (pas.proj env)) (sd.proj i env)
  | [], _, _, _ => rfl
  | _ :: as, _, pas, sd => by
    let pTail : CtxProj.{0} (skBlk as) c₂ := (CtxProj.tail.{0} _ _).comp pas
    exact skolemRev_go_proj i env as pTail _

private theorem skolemRev_proj {M : Type} (i : M) (bs : List ℕ) {c₁ c₂ : List ℕ}
    (pbs : CtxProj.{0} (skBlk bs) c₂) (pbase : CtxProj.{0} c₁ c₂) (env : RelEnv M c₂) :
    (SliceProj.skolemRev bs pbs pbase).proj i env =
      appRev bs (slEnv i (pbs.proj env)) (pbase.proj env) :=
  skolemRev_go_proj i env bs pbs (SliceProj.ofCtxProj pbase)

private theorem revPrepend_append : ∀ (a b ctx : List ℕ),
    revP (a ++ b) ctx = revP b (revP a ctx)
  | [], _, _ => rfl
  | r :: a, b, ctx => revPrepend_append a b (r :: ctx)

private def joinRelEnv {M : Type w} :
    (a b : List ℕ) → RelEnv M a → RelEnv M b → RelEnv M (a ++ b)
  | [], _, _, eb => eb
  | _ :: a, b, (S, ea), eb => (S, joinRelEnv a b ea eb)

private def splitRelEnvL {M : Type w} : (a b : List ℕ) → RelEnv M (a ++ b) → RelEnv M a
  | [], _, _ => ⟨⟩
  | _ :: a, b, (S, e) => (S, splitRelEnvL a b e)

private def splitRelEnvR {M : Type w} : (a b : List ℕ) → RelEnv M (a ++ b) → RelEnv M b
  | [], _, e => e
  | _ :: a, b, (_, e) => splitRelEnvR a b e

private theorem join_splitRelEnv {M : Type w} :
    ∀ (a b : List ℕ) (e : RelEnv M (a ++ b)),
      joinRelEnv a b (splitRelEnvL a b e) (splitRelEnvR a b e) = e
  | [], _, _ => rfl
  | _ :: a, b, (S, e) => congrArg (S, ·) (join_splitRelEnv a b e)

private theorem appendRevEnv_join {M : Type w} :
    ∀ (a b ctx : List ℕ) (ea : RelEnv M a) (eb : RelEnv M b) (env : RelEnv M ctx),
      revPrepend_append a b ctx ▸ appRev (a ++ b) (joinRelEnv a b ea eb) env =
        appRev b eb (appRev a ea env)
  | [], _, _, PUnit.unit, _, _ => rfl
  | r :: a, b, ctx, (S, ea), eb, env => appendRevEnv_join a b (r :: ctx) ea eb (S, env)

private theorem reidxBCtx {c₁ c₂ : List ℕ} (h : c₁ = c₂) :
    ∀ (blocks : List (List ℕ)), bCtx blocks c₁ = bCtx blocks c₂
  | [] => h
  | bs :: rest => reidxBCtx (congrArg (revP bs) h) rest

private theorem flatten_cast_eq {M : Type w} {c₁ c₂ : List ℕ} (h : c₁ = c₂)
    (blocks : List (List ℕ)) (B : BlocksEnv M blocks) (env : RelEnv M c₁) :
    reidxBCtx h blocks ▸ flatBEnv blocks B env =
      flatBEnv blocks B (h ▸ env) := by
  cases h; rfl

private def fixZ {ctx : List ℕ} : List ℕ → NFO ctx → NFO ctx
  | _, .falsum => .falsum
  | bd, .eq x y => .eq (if x ∈ bd then x else 0) (if y ∈ bd then y else 0)
  | bd, .app j xs => .app j (fun k => if xs k ∈ bd then xs k else 0)
  | bd, .imp a b => .imp (fixZ bd a) (fixZ bd b)
  | bd, .all x a => .all x (fixZ (x :: bd) a)

private theorem eval_fixFreeToZero_indep {M : Type w} {ctx : List ℕ} (E : RelEnv M ctx) :
    ∀ (φ : NFO ctx) (bd : List ℕ) (v₁ v₂ : ℕ → M),
      (0 : ℕ) ∈ bd → (∀ x ∈ bd, v₁ x = v₂ x) →
        ((fixZ bd φ).eval E v₁ ↔ (fixZ bd φ).eval E v₂)
  | .falsum, _, _, _, _, _ => Iff.rfl
  | .eq x y, bd, v₁, v₂, h0, hbd => by
    have hx : v₁ (if x ∈ bd then x else 0) = v₂ (if x ∈ bd then x else 0) := by
      by_cases h : x ∈ bd
      · simp only [if_pos h]; exact hbd x h
      · simp only [if_neg h]; exact hbd 0 h0
    have hy : v₁ (if y ∈ bd then y else 0) = v₂ (if y ∈ bd then y else 0) := by
      by_cases h : y ∈ bd
      · simp only [if_pos h]; exact hbd y h
      · simp only [if_neg h]; exact hbd 0 h0
    change v₁ _ = v₁ _ ↔ v₂ _ = v₂ _; rw [hx, hy]
  | .app j xs, bd, v₁, v₂, h0, hbd => by
    have hxs : (fun k => v₁ (if xs k ∈ bd then xs k else 0)) =
        fun k => v₂ (if xs k ∈ bd then xs k else 0) := funext fun k => by
      by_cases h : xs k ∈ bd
      · simp only [if_pos h]; exact hbd _ h
      · simp only [if_neg h]; exact hbd 0 h0
    change (fun k => v₁ (if xs k ∈ bd then xs k else 0)) ∈ E.get j ↔
      (fun k => v₂ (if xs k ∈ bd then xs k else 0)) ∈ E.get j
    rw [hxs]
  | .imp a b, bd, v₁, v₂, h0, hbd =>
    imp_congr (eval_fixFreeToZero_indep E a bd v₁ v₂ h0 hbd)
      (eval_fixFreeToZero_indep E b bd v₁ v₂ h0 hbd)
  | .all x a, bd, v₁, v₂, h0, hbd =>
    forall_congr' fun z => eval_fixFreeToZero_indep E a (x :: bd)
      (Function.update v₁ x z) (Function.update v₂ x z)
      (List.mem_cons_of_mem x h0) fun y hy => by
        by_cases hyx : y = x
        · subst hyx; simp only [Function.update_self]
        · simp only [Function.update_of_ne hyx]
          exact hbd y ((List.mem_cons.1 hy).resolve_left hyx)

private def NFO.AllVarsIn {ctx : List ℕ} : List ℕ → NFO ctx → Prop
  | _, .falsum => True
  | bd, .eq x y => x ∈ bd ∧ y ∈ bd
  | bd, .app _ xs => ∀ k, xs k ∈ bd
  | bd, .imp a b => a.AllVarsIn bd ∧ b.AllVarsIn bd
  | bd, .all x a => a.AllVarsIn (x :: bd)

private theorem allVars_congr {M : Type w} {ctx : List ℕ} (E : RelEnv M ctx) :
    ∀ (φ : NFO ctx) (bd : List ℕ), φ.AllVarsIn bd → ∀ (v₁ v₂ : ℕ → M),
      (∀ x ∈ bd, v₁ x = v₂ x) → (φ.eval E v₁ ↔ φ.eval E v₂)
  | .falsum, _, _, _, _, _ => Iff.rfl
  | .eq x y, _, ⟨hx, hy⟩, v₁, v₂, h => by change v₁ x = v₁ y ↔ v₂ x = v₂ y; rw [h x hx, h y hy]
  | .app j xs, _, hxs, v₁, v₂, h => by
    have he : (fun k => v₁ (xs k)) = fun k => v₂ (xs k) := funext fun k => h _ (hxs k)
    change (fun k => v₁ (xs k)) ∈ E.get j ↔ (fun k => v₂ (xs k)) ∈ E.get j; rw [he]
  | .imp a b, bd, ⟨ha, hb⟩, v₁, v₂, h =>
    imp_congr (allVars_congr E a bd ha v₁ v₂ h) (allVars_congr E b bd hb v₁ v₂ h)
  | .all x a, bd, ha, v₁, v₂, h =>
    forall_congr' fun z => allVars_congr E a (x :: bd) ha _ _ fun y hy => by
      by_cases hyx : y = x
      · subst hyx; simp only [Function.update_self]
      · simp only [Function.update_of_ne hyx]; exact h y ((List.mem_cons.1 hy).resolve_left hyx)

private theorem allVars_fixZ {ctx : List ℕ} :
    ∀ (φ : NFO ctx) (bd : List ℕ), (0 : ℕ) ∈ bd → (fixZ bd φ).AllVarsIn bd
  | .falsum, _, _ => trivial
  | .eq x y, bd, h0 =>
    ⟨by by_cases h : x ∈ bd <;> simp only [h, ↓reduceIte, h0],
      by by_cases h : y ∈ bd <;> simp only [h, ↓reduceIte, h0]⟩
  | .app _ xs, bd, h0 => fun k => by by_cases h : xs k ∈ bd <;> simp only [h, ↓reduceIte, h0]
  | .imp a b, bd, h0 => ⟨allVars_fixZ a bd h0, allVars_fixZ b bd h0⟩
  | .all x a, bd, h0 => allVars_fixZ a (x :: bd) (List.mem_cons_of_mem x h0)

private theorem allVarsIn_liftProj {c₁ c₂ : List ℕ} (p : CtxProj.{w} c₁ c₂) :
    ∀ (φ : NFO c₁) (bd : List ℕ), φ.AllVarsIn bd → (φ.liftProj p).AllVarsIn bd
  | .falsum, _, _ => trivial
  | .eq _ _, _, h => h
  | .app _ _, _, h => fun _ => h _
  | .imp a b, bd, ⟨ha, hb⟩ => ⟨allVarsIn_liftProj p a bd ha, allVarsIn_liftProj p b bd hb⟩
  | .all x a, bd, ha => allVarsIn_liftProj p a (x :: bd) ha

private theorem allVars_slice {c₁ c₂ : List ℕ} (sp : SliceProj c₁ c₂)
    (h0 : ∀ (j : Fin c₁.length) (xs : Fin (c₁.get j) → ℕ) (bd : List ℕ),
      (0 : ℕ) ∈ bd → (∀ k, xs k ∈ bd) → (sp.mapAtom j xs).AllVarsIn bd) :
    ∀ (φ : NFO c₁) (bd : List ℕ), (0 : ℕ) ∈ bd → φ.AllVarsIn bd →
      (φ.applySlice sp).AllVarsIn bd
  | .falsum, _, _, _ => trivial
  | .eq _ _, _, _, h => h
  | .app j xs, bd, hb0, h => h0 j xs bd hb0 h
  | .imp a b, bd, hb0, ⟨ha, hb⟩ =>
    ⟨allVars_slice sp h0 a bd hb0 ha, allVars_slice sp h0 b bd hb0 hb⟩
  | .all x a, bd, hb0, ha =>
    allVars_slice sp h0 a (x :: bd) (List.mem_cons_of_mem x hb0) ha

private theorem eval_fixFreeToZero {M : Type w} {ctx : List ℕ} :
    ∀ (bd : List ℕ) (E : RelEnv M ctx) (φ : NFO ctx), φ.NoBindZero → ∀ (v : ℕ → M),
      (fixZ bd φ).eval E v ↔
        φ.eval E (fun x => if x ∈ bd then v x else v 0)
  | _, _, .falsum, _, _ => Iff.rfl
  | bd, _, .eq x y, _, v => by
    have h (z : ℕ) : v (if z ∈ bd then z else 0) = if z ∈ bd then v z else v 0 := by
      by_cases hz : z ∈ bd <;> simp only [hz, ↓reduceIte]
    change v (if x ∈ bd then x else 0) = v (if y ∈ bd then y else 0) ↔
      (if x ∈ bd then v x else v 0) = (if y ∈ bd then v y else v 0)
    rw [h x, h y]
  | bd, E, .app j xs, _, v => by
    have h : (fun k => v (if xs k ∈ bd then xs k else 0)) =
        fun k => if xs k ∈ bd then v (xs k) else v 0 :=
      funext fun k => by by_cases hz : xs k ∈ bd <;> simp only [hz, ↓reduceIte]
    change (fun k => v (if xs k ∈ bd then xs k else 0)) ∈ E.get j ↔
      (fun k => if xs k ∈ bd then v (xs k) else v 0) ∈ E.get j
    rw [h]
  | bd, E, .imp a b, h, v =>
    imp_congr (eval_fixFreeToZero bd E a h.1 v) (eval_fixFreeToZero bd E b h.2 v)
  | bd, E, .all x a, h, v => forall_congr' fun z =>
    (eval_fixFreeToZero (x :: bd) E a h.2 (Function.update v x z)).trans (by
      have hv : (fun y => if y ∈ x :: bd then Function.update v x z y
          else Function.update v x z 0) =
          Function.update (fun y => if y ∈ bd then v y else v 0) x z := funext fun y => by
        by_cases hyx : y = x
        · subst hyx; simp only [List.mem_cons_self, ↓reduceIte, Function.update_self]
        · have hm : y ∈ x :: bd ↔ y ∈ bd :=
            ⟨fun hy => (List.mem_cons.1 hy).resolve_left hyx, List.mem_cons_of_mem x⟩
          by_cases hyb : y ∈ bd
          · rw [if_pos (hm.2 hyb), Function.update_of_ne hyx, Function.update_of_ne hyx, if_pos hyb]
          · rw [if_neg (mt hm.1 hyb), Function.update_of_ne (Ne.symm h.1),
              Function.update_of_ne hyx, if_neg hyb]
      rw [hv])

private theorem fixFreeToZero_noBindZero {ctx : List ℕ} :
    ∀ (bd : List ℕ) {φ : NFO ctx}, φ.NoBindZero → (fixZ bd φ).NoBindZero
  | _, .falsum, _ => trivial
  | _, .eq _ _, _ => trivial
  | _, .app _ _, _ => trivial
  | bd, .imp _ _, h => And.intro (fixFreeToZero_noBindZero bd h.1) (fixFreeToZero_noBindZero bd h.2)
  | bd, .all x _, h => And.intro h.1 (fixFreeToZero_noBindZero (x :: bd) h.2)

private def IsCBDef (hctx : List ℕ) (b : Bool) (m : ℕ)
    (Pred : ∀ {M : Type}, RelEnv M hctx → Prop) : Prop :=
  ∃ (blocks : List (List ℕ)),
    blocks.length = m ∧
    (∀ bs ∈ blocks, ∀ r ∈ bs, 0 < r) ∧
    ∃ (φ : NFO (bCtx blocks hctx)), φ.AllVarsIn [] ∧
      ∀ (M : Type) (henv : RelEnv M hctx) (v : ℕ → M),
        evB b blocks
          (fun B => φ.eval (flatBEnv blocks B henv) v) ↔ Pred henv

private theorem peelParamDef {hctx : List ℕ} {b : Bool} {m : ℕ}
    {Pred : ∀ {M : Type}, RelEnv M hctx → M → Prop}
    (h : IsPBDef hctx b (m + 1) Pred) :
    ∃ (bs : List ℕ), (∀ r ∈ bs, 0 < r) ∧
      ∃ (rest : List (List ℕ)), rest.length = m ∧ (∀ cs ∈ rest, ∀ r ∈ cs, 0 < r) ∧
      ∃ (φ : NFO (bCtx rest (revP bs hctx))), φ.NoBindZero ∧
        ∀ (M : Type) (henv : RelEnv M hctx) (v : ℕ → M),
          (if b then
            ∃ benv : RelEnv M bs, evB false rest
              (fun B => φ.eval (flatBEnv rest B (appRev bs benv henv)) v)
           else
            ∀ benv : RelEnv M bs, evB true rest
              (fun B => φ.eval (flatBEnv rest B (appRev bs benv henv)) v)) ↔
          Pred henv (v 0) := by
  obtain ⟨blocks, hlen, hpos, φ₀, hφ₀⟩ := h
  cases blocks with
  | nil => exact False.elim (Nat.noConfusion hlen)
  | cons bs rest =>
    refine ⟨bs, hpos bs List.mem_cons_self, rest, Nat.succ.inj hlen,
      fun cs hcs => hpos cs (List.mem_cons_of_mem bs hcs), φ₀.protectZero,
      φ₀.protectZero_noBindZero, fun M henv v => ?_⟩
    let v' : ℕ → M := fun x => if x = 0 then v 0 else v (x + 1)
    have hv0 : v' 0 = v 0 := if_pos rfl
    have heq := hφ₀ M henv v'
    rw [hv0] at heq
    cases b
    · refine (forall_congr' fun benv => evalBlocks_congr true rest fun B =>
        NFO.eval_protectZero _ φ₀ v).trans heq
    · refine (exists_congr fun benv => evalBlocks_congr false rest fun B =>
        NFO.eval_protectZero _ φ₀ v).trans heq

private theorem fixFreeToZero_allVarsIn {ctx : List ℕ} {bd : List ℕ} (h0 : (0 : ℕ) ∈ bd)
    (φ : NFO ctx) : (fixZ bd φ).AllVarsIn bd :=
  allVars_fixZ φ bd h0

private theorem consHead_allVarsIn {r : ℕ} {c₁ c₂ : List ℕ} (sp : SliceProj c₁ c₂)
    (h : ∀ j xs (bd : List ℕ), (0 : ℕ) ∈ bd → (∀ k, xs k ∈ bd) → (sp.mapAtom j xs).AllVarsIn bd) :
    ∀ j xs (bd : List ℕ), (0 : ℕ) ∈ bd → (∀ k, xs k ∈ bd) →
      ((SliceProj.consHead (r := r) sp).mapAtom j xs).AllVarsIn bd := fun j =>
  Fin.cases (fun _ _ _ hxs => hxs)
    (fun k xs bd hb0 hxs => allVarsIn_liftProj _ _ bd (h k xs bd hb0 hxs)) j

private theorem liftRev_allVarsIn :
    ∀ (bs : List ℕ) {c₁ c₂ : List ℕ} (sp : SliceProj c₁ c₂),
      (∀ j xs (bd : List ℕ), (0 : ℕ) ∈ bd → (∀ k, xs k ∈ bd) → (sp.mapAtom j xs).AllVarsIn bd) →
      ∀ j xs (bd : List ℕ), (0 : ℕ) ∈ bd → (∀ k, xs k ∈ bd) →
        ((SliceProj.liftRev bs sp).mapAtom j xs).AllVarsIn bd
  | [], _, _, _, h => h
  | _ :: bs, _, _, sp, h => liftRev_allVarsIn bs (SliceProj.consHead sp) (consHead_allVarsIn sp h)

private theorem skolemRevAux_allVarsIn :
    ∀ (as : List ℕ) {d c₂ : List ℕ} (pas : CtxProj.{0} (skBlk as) c₂) (sd : SliceProj d c₂),
      (∀ j xs (bd : List ℕ), (0 : ℕ) ∈ bd → (∀ k, xs k ∈ bd) → (sd.mapAtom j xs).AllVarsIn bd) →
      ∀ j xs (bd : List ℕ), (0 : ℕ) ∈ bd → (∀ k, xs k ∈ bd) →
        ((SliceProj.skolemRev.go as pas sd).mapAtom j xs).AllVarsIn bd
  | [], _, _, _, _, h => h
  | r :: as, d, _, pas, sd, h =>
    skolemRevAux_allVarsIn as _ _ fun j =>
      Fin.cases
        (motive := fun j : Fin (r :: d).length => ∀ (xs : Fin ((r :: d).get j) → ℕ) (bd : List ℕ),
          (0 : ℕ) ∈ bd → (∀ k, xs k ∈ bd) →
            (Fin.cases (motive := fun i : Fin (r :: d).length => (Fin ((r :: d).get i) → ℕ) → NFO _)
              (fun (ys : Fin r → ℕ) =>
                ((CtxProj.head (r + 1) (skBlk as)).comp pas).atom
                  ⟨0, Nat.zero_lt_one⟩ (Fin.cons 0 ys))
              (fun k ys => sd.mapAtom k ys) j xs).AllVarsIn bd)
        (fun xs bd hb0 hxs m => Fin.cases (motive := fun t : Fin (r + 1) =>
          @Fin.cons r (fun _ => ℕ) 0 xs t ∈ bd) hb0 hxs
          (Fin.cast (((CtxProj.head (r + 1) (skBlk as)).comp pas).arity_eq
            ⟨0, Nat.zero_lt_one⟩) m))
        (fun k xs bd hb0 hxs => h k xs bd hb0 hxs) j

private theorem skolemRev_allVarsIn (bs : List ℕ) {hctx c₂ : List ℕ}
    (pbs : CtxProj.{0} (skBlk bs) c₂) (pbase : CtxProj.{0} hctx c₂) :
    ∀ j xs (bd : List ℕ), (0 : ℕ) ∈ bd → (∀ k, xs k ∈ bd) →
      ((SliceProj.skolemRev bs pbs pbase).mapAtom j xs).AllVarsIn bd :=
  skolemRevAux_allVarsIn bs pbs (SliceProj.ofCtxProj pbase) (fun _ _ _ _ hxs _ => hxs _)

private theorem mergeBaseMat {hctx b1 b2 cP cQ : List ℕ} (pOm : CtxProj.{0} [1] hctx)
    (spP : SliceProj cP (bCtx [b1, b2] hctx)) (spQ : SliceProj cQ (bCtx [b1, b2] hctx))
    (hspP : ∀ j xs bd, (0 : ℕ) ∈ bd → (∀ k, xs k ∈ bd) → (spP.mapAtom j xs).AllVarsIn bd)
    (hspQ : ∀ j xs bd, (0 : ℕ) ∈ bd → (∀ k, xs k ∈ bd) → (spQ.mapAtom j xs).AllVarsIn bd)
    (φP : NFO cP) (hnbP : φP.NoBindZero) (φQ : NFO cQ) (hnbQ : φQ.NoBindZero) :
    ∃ mat : NFO (bCtx [b1, b2] hctx), mat.AllVarsIn [] ∧
      ∀ (M : Type) (henv : RelEnv M hctx) (e1 : RelEnv M b1) (e2 : RelEnv M b2) (v : ℕ → M),
        mat.eval (flatBEnv [b1, b2] (e1, (e2, empEnv M)) henv) v ↔
          ∀ i : M, ![i] ∈ (pOm.proj henv).1 →
            (φP.eval (spP.proj i (appRev b2 e2 (appRev b1 e1 henv))) (fun _ => i) →
              φQ.eval (spQ.proj i (appRev b2 e2 (appRev b1 e1 henv))) (fun _ => i)) := by
  let pBase : CtxProj.{0} hctx (bCtx [b1, b2] hctx) :=
    (CtxProj.ofRBase.{0} b1 hctx).comp (CtxProj.ofRBase.{0} b2 (revP b1 hctx))
  let h0 : (0 : ℕ) ∈ ([0] : List ℕ) := List.mem_singleton.2 rfl
  refine ⟨NFO.all 0 (((pOm.comp pBase).atom ⟨0, Nat.zero_lt_one⟩ ![0]).imp
    (((fixZ [0] φP).applySlice spP).imp ((fixZ [0] φQ).applySlice spQ))),
    ⟨fun k => Fin.cases (motive := fun j : Fin 1 => (![0] : Fin 1 → ℕ) j ∈ ([0] : List ℕ))
        h0 (fun j => Fin.elim0 j) (Fin.cast ((pOm.comp pBase).arity_eq ⟨0, Nat.zero_lt_one⟩) k),
      allVars_slice spP hspP _ [0] h0 (fixFreeToZero_allVarsIn h0 φP),
      allVars_slice spQ hspQ _ [0] h0 (fixFreeToZero_allVarsIn h0 φQ)⟩,
    fun M henv e1 e2 v => forall_congr' fun i => ?_⟩
  let E := appRev b2 e2 (appRev b1 e1 henv)
  let vi := Function.update v 0 i
  have hvi0 : vi 0 = i := Function.update_self 0 i v
  have hveq : (fun x => if x ∈ ([0] : List ℕ) then vi x else vi 0) = fun _ => i :=
    funext fun x => by
      by_cases hx : x ∈ ([0] : List ℕ)
      · rw [if_pos hx, List.mem_singleton.1 hx, hvi0]
      · rw [if_neg hx, hvi0]
  have hbaseE : pBase.proj E = henv := by
    change (CtxProj.ofRBase.{0} b1 hctx).proj ((CtxProj.ofRBase.{0} b2 _).proj E) = henv
    rw [ofRevBase_appendRevEnv, ofRevBase_appendRevEnv]
  have hom : ((pOm.comp pBase).atom ⟨0, Nat.zero_lt_one⟩ ![0]).eval E vi ↔
      ![i] ∈ (pOm.proj henv).1 :=
    ((pOm.comp pBase).eval_atom ⟨0, Nat.zero_lt_one⟩ ![0] E vi).trans (by
      change (fun k => vi (![0] k)) ∈ (pOm.proj (pBase.proj E)).1 ↔ _
      rw [hbaseE]; exact Iff.of_eq (congrArg (· ∈ (pOm.proj henv).1) (fin1_eq i _ hvi0)))
  have hsl {c : List ℕ} (sp : SliceProj c _) (f : NFO c) (hnb : f.NoBindZero) :
      ((fixZ [0] f).applySlice sp).eval E vi ↔ f.eval (sp.proj i E) (fun _ => i) :=
    (NFO.eval_applySlice sp E _ (fixFreeToZero_noBindZero [0] hnb) vi).trans
      ((eval_fixFreeToZero [0] _ f hnb vi).trans (by rw [hveq, hvi0]))
  exact imp_congr hom (imp_congr (hsl spP φP hnbP) (hsl spQ φQ hnbQ))

private theorem liftParamSlice {hctx' c0 : List ℕ} (b : Bool) (m : ℕ)
    (rb : List (List ℕ)) (hr : rb.length = m) (hrp : ∀ cs ∈ rb, ∀ r ∈ cs, 0 < r)
    (sp : SliceProj c0 hctx') (f : NFO (bCtx rb c0)) (hnb : f.NoBindZero) :
    IsPBDef hctx' b m (fun env' i =>
      evB b rb fun B => f.eval (flatBEnv rb B (sp.proj i env')) (fun _ => i)) :=
  ⟨rb, hr, hrp, (fixZ [0] f).applySlice (SliceProj.liftBlocks rb sp),
    fun _ env' v => evalBlocks_congr b rb fun B =>
      (NFO.eval_applySlice _ _ _ (fixFreeToZero_noBindZero [0] hnb) v).trans
        ((eval_fixFreeToZero [0] _ f hnb v).trans (by
          have hv : (fun x => if x ∈ ([0] : List ℕ) then v x else v 0) = fun _ => v 0 :=
            funext fun x => by
              by_cases hx : x ∈ ([0] : List ℕ)
              · rw [if_pos hx, List.mem_singleton.1 hx]
              · rw [if_neg hx]
          rw [hv, liftBlocks_proj]))⟩

private theorem mergeStepPack {hctx b1 b2 : List ℕ} (b : Bool) (m : ℕ)
    (hb1 : ∀ r ∈ b1, 0 < r) (hb2 : ∀ r ∈ b2, 0 < r)
    {R : ∀ {M : Type}, RelEnv M (revP b2 (revP b1 hctx)) → Prop}
    (hR : IsCBDef (revP b2 (revP b1 hctx)) (!b) (m + 2) R)
    {Goal : ∀ {M : Type}, RelEnv M hctx → Prop}
    (hiff : ∀ (M : Type) (henv : RelEnv M hctx),
      (if b then ∃ e1 : RelEnv M b1, ∀ e2 : RelEnv M b2, R (appRev b2 e2 (appRev b1 e1 henv))
       else ∀ e1 : RelEnv M b1, ∃ e2 : RelEnv M b2, R (appRev b2 e2 (appRev b1 e1 henv))) ↔
      Goal henv) :
    IsCBDef hctx b (m + 3) Goal := by
  obtain ⟨rbs, hrlen, hrpos, φR, hφRcl, hφR⟩ := hR
  cases rbs with
  | nil => exact False.elim (Nat.noConfusion hrlen)
  | cons c0 crest =>
    have hEq : bCtx crest (revP (b2 ++ c0) (revP b1 hctx)) =
        bCtx (c0 :: crest) (revP b2 (revP b1 hctx)) :=
      reidxBCtx (revPrepend_append b2 c0 (revP b1 hctx)) crest
    have hcl : (hEq.symm ▸ φR).AllVarsIn [] := by
      have hc : ∀ {x y : List ℕ} (h : x = y) (g : NFO x), g.AllVarsIn [] → (h ▸ g).AllVarsIn [] :=
        by intro _ _ h _ hg; cases h; exact hg
      exact hc hEq.symm φR hφRcl
    refine ⟨b1 :: (b2 ++ c0) :: crest, congrArg Nat.succ hrlen, fun cs hcs r hr => ?_,
      hEq.symm ▸ φR, hcl, fun M henv v => ?_⟩
    · rcases List.mem_cons.1 hcs with rfl | hcs'
      · exact hb1 r hr
      · rcases List.mem_cons.1 hcs' with rfl | hcs''
        · exact (List.mem_append.1 hr).elim (hb2 r) (hrpos c0 List.mem_cons_self r)
        · exact hrpos cs (List.mem_cons_of_mem c0 hcs'') r hr
    · have hj (e1 : RelEnv M b1) (e2 : RelEnv M b2) (eC : RelEnv M c0) :
          evB b crest (fun B => (hEq.symm ▸ φR).eval
            (flatBEnv crest B (appRev (b2 ++ c0) (joinRelEnv b2 c0 e2 eC)
              (appRev b1 e1 henv))) v) ↔
          evB b crest (fun B => φR.eval
            (flatBEnv crest B (appRev c0 eC (appRev b2 e2 (appRev b1 e1 henv)))) v) :=
        evalBlocks_congr b crest fun B => by
          have h1 := appendRevEnv_join b2 c0 (revP b1 hctx) e2 eC (appRev b1 e1 henv)
          have h2 := flatten_cast_eq (revPrepend_append b2 c0 (revP b1 hctx)) crest B
            (appRev (b2 ++ c0) (joinRelEnv b2 c0 e2 eC) (appRev b1 e1 henv))
          rw [h1] at h2; rw [← h2]
          generalize revPrepend_append b2 c0 (revP b1 hctx) = hp
          generalize flatBEnv crest B _ = E0
          have hh : reidxBCtx hp crest = hEq := rfl; rw [hh]
          have hce : ∀ {x y : List ℕ} (h : x = y) (g : NFO y) (X : RelEnv M x),
              (h.symm ▸ g).eval X v ↔ g.eval (h ▸ X) v := by intro _ _ h _ _; cases h; exact Iff.rfl
          exact hce hEq φR E0
      refine (?_ : evB b (b1 :: (b2 ++ c0) :: crest) _ ↔ _).trans (hiff M henv)
      cases b
      · simp only [evB, Bool.false_eq_true, ↓reduceIte]
        exact forall_congr' fun e1 =>
          ⟨fun ⟨e2C, h⟩ => ⟨splitRelEnvL b2 c0 e2C, (hφR M _ v).1
              ⟨splitRelEnvR b2 c0 e2C, (hj e1 _ _).1 ((join_splitRelEnv b2 c0 e2C).symm ▸ h)⟩⟩,
            fun ⟨e2, h⟩ => let ⟨eC, heC⟩ := (hφR M _ v).2 h
              ⟨joinRelEnv b2 c0 e2 eC, (hj e1 e2 eC).2 heC⟩⟩
      · simp only [evB, ↓reduceIte]
        exact exists_congr fun e1 =>
          ⟨fun h e2 => (hφR M _ v).1 fun eC => (hj e1 e2 eC).1 (h (joinRelEnv b2 c0 e2 eC)),
            fun h e2C => join_splitRelEnv b2 c0 e2C ▸
              (hj e1 _ _).2 ((hφR M _ v).2 (h (splitRelEnvL b2 c0 e2C)) (splitRelEnvR b2 c0 e2C))⟩

private theorem mergeImplBlocks :
    ∀ (m : ℕ) (b : Bool) {hctx : List ℕ} (pOm : CtxProj.{0} [1] hctx)
      {P Q : ∀ {M : Type}, RelEnv M hctx → M → Prop},
      IsPBDef hctx b (m + 1) P → IsPBDef hctx b (m + 1) Q →
      IsCBDef hctx b (m + 2)
        (fun henv => ∀ i, ![i] ∈ (pOm.proj henv).1 → (P henv i → Q henv i))
  | 0, true, hctx, pOm, P, Q, hP, hQ => by
    obtain ⟨bsP, hposP, restP, hrP, _, φP, hnbP, hevP⟩ := peelParamDef hP
    obtain ⟨bsQ, _, restQ, hrQ, _, φQ, hnbQ, hevQ⟩ := peelParamDef hQ
    cases List.eq_nil_of_length_eq_zero hrP; cases List.eq_nil_of_length_eq_zero hrQ
    let c1 := revP (skBlk bsQ) hctx
    let pC1 := CtxProj.ofRBase.{0} bsP c1
    let pSkQ := (CtxProj.ofRHead.{0} (skBlk bsQ) hctx).comp pC1
    let pBase := (CtxProj.ofRBase.{0} (skBlk bsQ) hctx).comp pC1
    let spP := SliceProj.liftRev bsP (SliceProj.ofCtxProj (CtxProj.ofRBase.{0} (skBlk bsQ) hctx))
    let spQ := SliceProj.skolemRev bsQ pSkQ pBase
    obtain ⟨mat, hcl, hmat⟩ := mergeBaseMat pOm spP spQ
      (liftRev_allVarsIn bsP _ fun _ _ _ _ hys _ => hys _)
      (skolemRev_allVarsIn bsQ pSkQ pBase) φP hnbP φQ hnbQ
    refine ⟨[skBlk bsQ, bsP], rfl, fun cs hcs r hr => by
        rcases List.mem_cons.1 hcs with rfl | h
        · exact skolemBlock_pos r hr
        · rcases List.mem_cons.1 h with rfl | h2
          · exact hposP r hr
          · exact False.elim (List.not_mem_nil h2),
      mat, hcl, fun M henv v => ?_⟩
    have hm (sQ : RelEnv M (skBlk bsQ)) (eP : RelEnv M bsP) :
        mat.eval (flatBEnv [skBlk bsQ, bsP] (sQ, (eP, empEnv M)) henv) v ↔
          ∀ i, ![i] ∈ (pOm.proj henv).1 → (φP.eval (appRev bsP eP henv) (fun _ => i) →
            φQ.eval (appRev bsQ (slEnv i sQ) henv) (fun _ => i)) :=
      (hmat M henv sQ eP v).trans (forall_congr' fun i => imp_congr_right fun _ => by
        have h1 : spP.proj i (appRev bsP eP (appRev (skBlk bsQ) sQ henv)) = appRev bsP eP henv := by
          rw [liftRev_proj]; change appRev bsP eP ((CtxProj.ofRBase.{0} _ _).proj _) = _
          rw [ofRevBase_appendRevEnv]
        have h2 : spQ.proj i (appRev bsP eP (appRev (skBlk bsQ) sQ henv)) =
            appRev bsQ (slEnv i sQ) henv := by
          rw [skolemRev_proj]
          change appRev bsQ (slEnv i ((CtxProj.ofRHead.{0} _ _).proj ((CtxProj.ofRBase.{0} _ _).proj
            _))) ((CtxProj.ofRBase.{0} _ _).proj ((CtxProj.ofRBase.{0} _ _).proj _)) = _
          rw [ofRevBase_appendRevEnv, ofRevHead_appendRevEnv, ofRevBase_appendRevEnv]
        rw [h1, h2])
    change (∃ sQ, ∀ eP, mat.eval _ v) ↔ _
    refine ⟨fun ⟨sQ, hsQ⟩ i hi hPi => ?_, fun hall => ?_⟩
    · have hPi' := (hevP M henv (fun _ => i)).2 hPi
      simp only [↓reduceIte, evB] at hPi'; obtain ⟨eP, heP⟩ := hPi'
      exact (hevQ M henv (fun _ => i)).1
        (by simp only [↓reduceIte, evB]; exact ⟨slEnv i sQ, (hm sQ eP).1 (hsQ eP) i hi heP⟩)
    · have hsel (i : M) : ∃ eQ, ![i] ∈ (pOm.proj henv).1 → P henv i →
          φQ.eval (appRev bsQ eQ henv) (fun _ => i) := by
        by_cases h : ![i] ∈ (pOm.proj henv).1 ∧ P henv i
        · have hQi := (hevQ M henv (fun _ => i)).2 (hall i h.1 h.2)
          simp only [↓reduceIte, evB] at hQi; exact ⟨hQi.choose, fun _ _ => hQi.choose_spec⟩
        · exact ⟨Classical.choice (relEnv_nonempty M bsQ), fun a b => False.elim (h ⟨a, b⟩)⟩
      choose F hF using hsel
      exact ⟨bdEnv F, fun eP => (hm (bdEnv F) eP).2 fun i hi heP => by
        rw [sliceRelEnv_bundle]
        exact hF i hi ((hevP M henv (fun _ => i)).1
          (by simp only [↓reduceIte, evB]; exact ⟨eP, heP⟩))⟩
  | 0, false, hctx, pOm, P, Q, hP, hQ => by
    obtain ⟨bsP, _, restP, hrP, _, φP, hnbP, hevP⟩ := peelParamDef hP
    obtain ⟨bsQ, hposQ, restQ, hrQ, _, φQ, hnbQ, hevQ⟩ := peelParamDef hQ
    cases List.eq_nil_of_length_eq_zero hrP; cases List.eq_nil_of_length_eq_zero hrQ
    let c1 := revP bsQ hctx
    let pC1 := CtxProj.ofRBase.{0} (skBlk bsP) c1
    let pSkP := CtxProj.ofRHead.{0} (skBlk bsP) c1
    let pBase := (CtxProj.ofRBase.{0} bsQ hctx).comp pC1
    let spP := SliceProj.skolemRev bsP pSkP pBase
    let spQ := (SliceProj.ofCtxProj (CtxProj.id.{0} c1)).compCtx pC1
    obtain ⟨mat, hcl, hmat⟩ := mergeBaseMat pOm spP spQ
      (skolemRev_allVarsIn bsP pSkP pBase)
      (fun j _ _ _ hys k => hys (Fin.cast (pC1.arity_eq j) k)) φP hnbP φQ hnbQ
    refine ⟨[bsQ, skBlk bsP], rfl, fun cs hcs r hr => by
        rcases List.mem_cons.1 hcs with rfl | h
        · exact hposQ r hr
        · rcases List.mem_cons.1 h with rfl | h2
          · exact skolemBlock_pos r hr
          · exact False.elim (List.not_mem_nil h2),
      mat, hcl, fun M henv v => ?_⟩
    have hm (eQ : RelEnv M bsQ) (sP : RelEnv M (skBlk bsP)) :
        mat.eval (flatBEnv [bsQ, skBlk bsP] (eQ, (sP, empEnv M)) henv) v ↔
          ∀ i, ![i] ∈ (pOm.proj henv).1 → (φP.eval (appRev bsP (slEnv i sP) henv) (fun _ => i) →
            φQ.eval (appRev bsQ eQ henv) (fun _ => i)) :=
      (hmat M henv eQ sP v).trans (forall_congr' fun i => imp_congr_right fun _ => by
        have h1 : spP.proj i (appRev (skBlk bsP) sP (appRev bsQ eQ henv)) =
            appRev bsP (slEnv i sP) henv := by
          rw [skolemRev_proj]; change appRev bsP (slEnv i (pSkP.proj _))
            ((CtxProj.ofRBase.{0} bsQ hctx).proj (pC1.proj _)) = _
          simp only [pSkP, pC1, ofRevHead_appendRevEnv, ofRevBase_appendRevEnv]
        have h2 : spQ.proj i (appRev (skBlk bsP) sP (appRev bsQ eQ henv)) = appRev bsQ eQ henv :=
          ofRevBase_appendRevEnv _ _ _ _
        rw [h1, h2])
    simp only [evB]
    refine ⟨fun hall i hi hPi => (hevQ M henv (fun _ => i)).1 (by
        simp only [Bool.false_eq_true, ↓reduceIte, evB]; intro eQ
        obtain ⟨sP, hsP⟩ := hall eQ
        have hPi' := (hevP M henv (fun _ => i)).2 hPi
        simp only [Bool.false_eq_true, ↓reduceIte, evB] at hPi'
        exact (hm eQ sP).1 hsP i hi (hPi' _)),
      fun hall eQ => ?_⟩
    have hsel (i : M) : ∃ eP, ![i] ∈ (pOm.proj henv).1 →
        φP.eval (appRev bsP eP henv) (fun _ => i) →
        φQ.eval (appRev bsQ eQ henv) (fun _ => i) := by
      by_cases h : ![i] ∈ (pOm.proj henv).1 ∧ ¬ φQ.eval (appRev bsQ eQ henv) (fun _ => i)
      · have hex : ∃ eP, ¬ φP.eval (appRev bsP eP henv) (fun _ => i) :=
          Classical.byContradiction fun hne => h.2 (by
            have hQ' := (hevQ M henv (fun _ => i)).2 (hall i h.1 ((hevP M henv (fun _ => i)).1 (by
              simp only [Bool.false_eq_true, ↓reduceIte, evB]
              exact fun eP => Classical.byContradiction fun hn => hne ⟨eP, hn⟩)))
            simp only [Bool.false_eq_true, ↓reduceIte, evB] at hQ'; exact hQ' eQ)
        exact ⟨hex.choose, fun _ hp => False.elim (hex.choose_spec hp)⟩
      · exact ⟨Classical.choice (relEnv_nonempty M bsP),
          fun hi _ => Classical.byContradiction fun hnq => h ⟨hi, hnq⟩⟩
    choose F hF using hsel
    exact ⟨bdEnv F, (hm eQ (bdEnv F)).2 fun i hi hp =>
      hF i hi (by rwa [sliceRelEnv_bundle] at hp)⟩
  | m + 1, true, hctx, pOm, P, Q, hP, hQ => by
    obtain ⟨bsP, hposP, restP, hrP, hrposP, φP, hnbP, hevP⟩ := peelParamDef hP
    obtain ⟨bsQ, _, restQ, hrQ, hrposQ, φQ, hnbQ, hevQ⟩ := peelParamDef hQ
    let c1 := revP (skBlk bsQ) hctx
    let pC1 := CtxProj.ofRBase.{0} bsP c1
    let pBase := (CtxProj.ofRBase.{0} (skBlk bsQ) hctx).comp pC1
    let spP0 := SliceProj.liftRev bsP (SliceProj.ofCtxProj (CtxProj.ofRBase.{0} (skBlk bsQ) hctx))
    let spQ0 := SliceProj.skolemRev bsQ ((CtxProj.ofRHead.{0} (skBlk bsQ) hctx).comp pC1) pBase
    refine mergeStepPack true m skolemBlock_pos hposP
      (mergeImplBlocks m false (pOm.comp pBase)
        (liftParamSlice false (m + 1) restP hrP hrposP spP0 φP hnbP)
        (liftParamSlice false (m + 1) restQ hrQ hrposQ spQ0 φQ hnbQ)) fun M henv => ?_
    have hE (sQ : RelEnv M (skBlk bsQ)) (eP : RelEnv M bsP) (i : M) :
        let E := appRev bsP eP (appRev (skBlk bsQ) sQ henv)
        (pOm.comp pBase).proj E = pOm.proj henv ∧
        spP0.proj i E = appRev bsP eP henv ∧
        spQ0.proj i E = appRev bsQ (slEnv i sQ) henv := by
      refine ⟨?_, ?_, ?_⟩
      · change pOm.proj ((CtxProj.ofRBase.{0} _ _).proj ((CtxProj.ofRBase.{0} _ _).proj _)) = _
        rw [ofRevBase_appendRevEnv, ofRevBase_appendRevEnv]
      · rw [liftRev_proj]; change appRev bsP eP ((CtxProj.ofRBase.{0} _ _).proj _) = _
        rw [ofRevBase_appendRevEnv]
      · rw [skolemRev_proj]
        change appRev bsQ (slEnv i ((CtxProj.ofRHead.{0} _ _).proj ((CtxProj.ofRBase.{0} _ _).proj
          _))) ((CtxProj.ofRBase.{0} _ _).proj ((CtxProj.ofRBase.{0} _ _).proj _)) = _
        rw [ofRevBase_appendRevEnv, ofRevHead_appendRevEnv, ofRevBase_appendRevEnv]
    simp only [↓reduceIte]
    refine ⟨fun ⟨sQ, hsQ⟩ i hi hPi => ?_, fun hall => ?_⟩
    · obtain ⟨eP, heP⟩ : ∃ eP, evB false restP _ := by
        simpa only [↓reduceIte] using (hevP M henv (fun _ => i)).2 hPi
      obtain ⟨h0, h1, h2⟩ := hE sQ eP i
      have hQi := hsQ eP i (h0.symm ▸ hi) (h1.symm ▸ heP); rw [h2] at hQi
      exact (hevQ M henv (fun _ => i)).1 (by simp only [↓reduceIte]; exact ⟨_, hQi⟩)
    · have hsel (i : M) : ∃ eQ, ![i] ∈ (pOm.proj henv).1 → P henv i →
          evB false restQ fun B => φQ.eval (flatBEnv restQ B (appRev bsQ eQ henv)) (fun _ => i) :=
        by by_cases h : ![i] ∈ (pOm.proj henv).1 ∧ P henv i
           · have hQi := (hevQ M henv (fun _ => i)).2 (hall i h.1 h.2)
             simp only [↓reduceIte] at hQi; exact ⟨hQi.choose, fun _ _ => hQi.choose_spec⟩
           · exact ⟨Classical.choice (relEnv_nonempty M bsQ), fun a b => False.elim (h ⟨a, b⟩)⟩
      choose F hF using hsel
      refine ⟨bdEnv F, fun eP i hi heP => ?_⟩
      obtain ⟨h0, h1, h2⟩ := hE (bdEnv F) eP i
      rw [h0] at hi; rw [h1] at heP; rw [h2, sliceRelEnv_bundle]
      exact hF i hi ((hevP M henv (fun _ => i)).1 (by simp only [↓reduceIte]; exact ⟨eP, heP⟩))
  | m + 1, false, hctx, pOm, P, Q, hP, hQ => by
    obtain ⟨bsP, _, restP, hrP, hrposP, φP, hnbP, hevP⟩ := peelParamDef hP
    obtain ⟨bsQ, hposQ, restQ, hrQ, hrposQ, φQ, hnbQ, hevQ⟩ := peelParamDef hQ
    let c1 := revP bsQ hctx
    let pC1 := CtxProj.ofRBase.{0} (skBlk bsP) c1
    let pBase := (CtxProj.ofRBase.{0} bsQ hctx).comp pC1
    let spP0 := SliceProj.skolemRev bsP (CtxProj.ofRHead.{0} (skBlk bsP) c1) pBase
    let spQ0 := (SliceProj.ofCtxProj (CtxProj.id.{0} c1)).compCtx pC1
    refine mergeStepPack false m hposQ skolemBlock_pos
      (mergeImplBlocks m true (pOm.comp pBase)
        (liftParamSlice true (m + 1) restP hrP hrposP spP0 φP hnbP)
        (liftParamSlice true (m + 1) restQ hrQ hrposQ spQ0 φQ hnbQ)) fun M henv => ?_
    have hE (eQ : RelEnv M bsQ) (sP : RelEnv M (skBlk bsP)) (i : M) :
        let E := appRev (skBlk bsP) sP (appRev bsQ eQ henv)
        (pOm.comp pBase).proj E = pOm.proj henv ∧
        spP0.proj i E = appRev bsP (slEnv i sP) henv ∧
        spQ0.proj i E = appRev bsQ eQ henv := by
      refine ⟨?_, ?_, ofRevBase_appendRevEnv _ _ _ _⟩
      · change pOm.proj ((CtxProj.ofRBase.{0} _ _).proj (pC1.proj _)) = _
        simp only [pC1, ofRevBase_appendRevEnv]
      · rw [skolemRev_proj]
        change appRev bsP (slEnv i ((CtxProj.ofRHead.{0} _ _).proj _))
          ((CtxProj.ofRBase.{0} _ _).proj (pC1.proj _)) = _
        simp only [pC1, ofRevHead_appendRevEnv, ofRevBase_appendRevEnv]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hall i hi hPi => (hevQ M henv (fun _ => i)).1 (by
        simp only [Bool.false_eq_true, ↓reduceIte]; intro eQ
        obtain ⟨sP, hsP⟩ := hall eQ
        obtain ⟨h0, h1, h2⟩ := hE eQ sP i
        have hPi' := (hevP M henv (fun _ => i)).2 hPi
        simp only [Bool.false_eq_true, ↓reduceIte] at hPi'
        have hQi := hsP i (h0.symm ▸ hi) (h1.symm ▸ hPi' (slEnv i sP)); rwa [h2] at hQi),
      fun hall eQ => ?_⟩
    have hsel (i : M) : ∃ eP, ![i] ∈ (pOm.proj henv).1 →
        (evB true restP fun B => φP.eval (flatBEnv restP B (appRev bsP eP henv)) (fun _ => i)) →
        (evB true restQ fun B => φQ.eval (flatBEnv restQ B (appRev bsQ eQ henv)) (fun _ => i)) := by
      by_cases h : ![i] ∈ (pOm.proj henv).1 ∧
          ¬ evB true restQ fun B => φQ.eval (flatBEnv restQ B (appRev bsQ eQ henv)) (fun _ => i)
      · have hex : ∃ eP, ¬ evB true restP fun B =>
            φP.eval (flatBEnv restP B (appRev bsP eP henv)) (fun _ => i) :=
          Classical.byContradiction fun hne => h.2 (by
            have hQi := (hevQ M henv (fun _ => i)).2 (hall i h.1 ((hevP M henv (fun _ => i)).1 (by
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact fun eP => Classical.byContradiction fun hn => hne ⟨eP, hn⟩)))
            simp only [Bool.false_eq_true, ↓reduceIte] at hQi; exact hQi eQ)
        exact ⟨hex.choose, fun _ hp => False.elim (hex.choose_spec hp)⟩
      · exact ⟨Classical.choice (relEnv_nonempty M bsP),
          fun hi _ => Classical.byContradiction fun hnq => h ⟨hi, hnq⟩⟩
    choose F hF using hsel
    refine ⟨bdEnv F, fun i hi hp => ?_⟩
    obtain ⟨h0, h1, h2⟩ := hE eQ (bdEnv F) i
    rw [h0] at hi; rw [h1, sliceRelEnv_bundle] at hp; rw [h2]; exact hF i hi hp

private def CtxProj.liftRev : (as : List ℕ) → {c₁ c₂ : List ℕ} →
    CtxProj.{w} c₁ c₂ → CtxProj.{w} (revP as c₁) (revP as c₂)
  | [], _, _, q => q
  | r :: as, _, c₂, q =>
      CtxProj.liftRev as (CtxProj.consPair (CtxProj.head r c₂) (q.comp (CtxProj.tail r c₂)))

private theorem liftRev_ctxProj {M : Type w} :
    ∀ (as : List ℕ) {c₁ c₂ : List ℕ} (q : CtxProj.{w} c₁ c₂)
      (be : RelEnv M as) (en : RelEnv M c₂),
      (CtxProj.liftRev as q).proj (appRev as be en) = appRev as be (q.proj en)
  | [], _, _, _, ⟨⟩, _ => rfl
  | r :: as, _, _, q, (S, be), en =>
    liftRev_ctxProj as (CtxProj.consPair (CtxProj.head r _) (q.comp (CtxProj.tail r _))) be (S, en)

private theorem eqRec_proj_apply {M : Type w} {sub c₁ c₂ : List ℕ} (h : c₂ = c₁)
    (p : CtxProj.{w} sub c₁) (x : RelEnv M c₂) :
    (h ▸ p : CtxProj.{w} sub c₂).proj x = p.proj (h ▸ x) := by
  cases h; rfl

private def CtxProj.liftAppendLeft (a c ctx : List ℕ) :
    CtxProj.{w} (revP a ctx) (revP (a ++ c) ctx) :=
  revPrepend_append a c ctx ▸ CtxProj.ofRBase c (revP a ctx)

private def CtxProj.liftAppendRight (a c ctx : List ℕ) :
    CtxProj.{w} (revP c ctx) (revP (a ++ c) ctx) :=
  revPrepend_append a c ctx ▸ CtxProj.liftRev c (CtxProj.ofRBase a ctx)

private theorem liftAppendLeft_proj {M : Type w} (a c ctx : List ℕ)
    (ea : RelEnv M a) (ec : RelEnv M c) (en : RelEnv M ctx) :
    (CtxProj.liftAppendLeft.{w} a c ctx).proj
      (appRev (a ++ c) (joinRelEnv a c ea ec) en) = appRev a ea en := by
  have h1 := appendRevEnv_join a c ctx ea ec en
  have hcast : (CtxProj.liftAppendLeft.{w} a c ctx).proj
      (appRev (a ++ c) (joinRelEnv a c ea ec) en) =
    (CtxProj.ofRBase.{w} c (revP a ctx)).proj
      (revPrepend_append a c ctx ▸ appRev (a ++ c) (joinRelEnv a c ea ec) en) := by
    exact eqRec_proj_apply (revPrepend_append a c ctx)
      (CtxProj.ofRBase c (revP a ctx)) _
  rw [hcast, h1, ofRevBase_appendRevEnv]

private theorem liftAppendRight_proj {M : Type w} (a c ctx : List ℕ)
    (ea : RelEnv M a) (ec : RelEnv M c) (en : RelEnv M ctx) :
    (CtxProj.liftAppendRight.{w} a c ctx).proj
      (appRev (a ++ c) (joinRelEnv a c ea ec) en) = appRev c ec en := by
  have h1 := appendRevEnv_join a c ctx ea ec en
  have hcast : (CtxProj.liftAppendRight.{w} a c ctx).proj
      (appRev (a ++ c) (joinRelEnv a c ea ec) en) =
    (CtxProj.liftRev.{w} c (CtxProj.ofRBase.{w} a ctx)).proj
      (revPrepend_append a c ctx ▸ appRev (a ++ c) (joinRelEnv a c ea ec) en) := by
    exact eqRec_proj_apply (revPrepend_append a c ctx)
      (CtxProj.liftRev c (CtxProj.ofRBase a ctx)) _
  rw [hcast, h1, liftRev_ctxProj, ofRevBase_appendRevEnv]

private def zipBlocks : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | a :: r1, c :: r2 => (a ++ c) :: zipBlocks r1 r2
  | _, _ => []

private def CtxProj.zipLeft : (b1 b2 : List (List ℕ)) → {c₁ c : List ℕ} →
    b1.length = b2.length → CtxProj.{w} c₁ c →
    CtxProj.{w} (bCtx b1 c₁) (bCtx (zipBlocks b1 b2) c)
  | [], [], _, _, _, p => p
  | a :: r1, d :: r2, _, c, hlen, p =>
      CtxProj.zipLeft r1 r2 (Nat.succ.inj hlen)
        ((CtxProj.liftRev a p).comp (CtxProj.liftAppendLeft a d c))

private def CtxProj.zipRight : (b1 b2 : List (List ℕ)) → {c₂ c : List ℕ} →
    b1.length = b2.length → CtxProj.{w} c₂ c →
    CtxProj.{w} (bCtx b2 c₂) (bCtx (zipBlocks b1 b2) c)
  | [], [], _, _, _, p => p
  | a :: r1, d :: r2, _, c, hlen, p =>
      CtxProj.zipRight r1 r2 (Nat.succ.inj hlen)
        ((CtxProj.liftRev d p).comp (CtxProj.liftAppendRight a d c))

private theorem eval_zipBlocks_conj {M : Type w} :
    ∀ (b : Bool) (b1 b2 : List (List ℕ)) (hlen : b1.length = b2.length)
      {c₁ c₂ c : List ℕ} (p₁ : CtxProj.{w} c₁ c) (p₂ : CtxProj.{w} c₂ c)
      (φ₁ : NFO (bCtx b1 c₁)) (φ₂ : NFO (bCtx b2 c₂))
      (en : RelEnv M c) (v : ℕ → M),
      evB b (zipBlocks b1 b2) (fun B =>
        ((φ₁.liftProj (CtxProj.zipLeft b1 b2 hlen p₁)).conj
          (φ₂.liftProj (CtxProj.zipRight b1 b2 hlen p₂))).eval
          (flatBEnv (zipBlocks b1 b2) B en) v) ↔
      evB b b1 (fun B₁ => φ₁.eval (flatBEnv b1 B₁ (p₁.proj en)) v) ∧
        evB b b2 (fun B₂ => φ₂.eval (flatBEnv b2 B₂ (p₂.proj en)) v)
  | _, [], [], _, _, _, _, p₁, p₂, φ₁, φ₂, en, v =>
    (NFO.eval_conj en _ _ v).trans
      (and_congr (NFO.eval_liftProj p₁ φ₁ en v) (NFO.eval_liftProj p₂ φ₂ en v))
  | false, a :: r1, d :: r2, hlen, _, _, c, p₁, p₂, φ₁, φ₂, en, v => by
    simp only [zipBlocks, evB]
    have hstep : ∀ (e1 : RelEnv M a) (e2 : RelEnv M d),
        evB true (zipBlocks r1 r2) (fun B =>
          ((φ₁.liftProj (CtxProj.zipLeft (a :: r1) (d :: r2) hlen p₁)).conj
            (φ₂.liftProj (CtxProj.zipRight (a :: r1) (d :: r2) hlen p₂))).eval
            (flatBEnv (zipBlocks r1 r2) B
              (appRev (a ++ d) (joinRelEnv a d e1 e2) en)) v) ↔
        evB true r1 (fun B₁ =>
            φ₁.eval (flatBEnv r1 B₁ (appRev a e1 (p₁.proj en))) v) ∧
          evB true r2 (fun B₂ =>
            φ₂.eval (flatBEnv r2 B₂ (appRev d e2 (p₂.proj en))) v) :=
      fun e1 e2 => (eval_zipBlocks_conj true r1 r2 (Nat.succ.inj hlen) _ _ φ₁ φ₂ _ v).trans (by
        have h1 : ((CtxProj.liftRev a p₁).comp (CtxProj.liftAppendLeft a d c)).proj
            (appRev (a ++ d) (joinRelEnv a d e1 e2) en) =
            appRev a e1 (p₁.proj en) := by
          change (CtxProj.liftRev a p₁).proj ((CtxProj.liftAppendLeft a d c).proj _) = _
          rw [liftAppendLeft_proj, liftRev_ctxProj]
        have h2 : ((CtxProj.liftRev d p₂).comp (CtxProj.liftAppendRight a d c)).proj
            (appRev (a ++ d) (joinRelEnv a d e1 e2) en) =
            appRev d e2 (p₂.proj en) := by
          change (CtxProj.liftRev d p₂).proj ((CtxProj.liftAppendRight a d c).proj _) = _
          rw [liftAppendRight_proj, liftRev_ctxProj]
        rw [h1, h2])
    refine ⟨fun hall => ⟨fun e1 => (hstep e1 (Classical.choice (relEnv_nonempty M d))).1
          (hall _) |>.1,
        fun e2 => (hstep (Classical.choice (relEnv_nonempty M a)) e2).1 (hall _) |>.2⟩,
      fun ⟨hA, hB⟩ e12 => ?_⟩
    rw [← join_splitRelEnv a d e12]
    exact (hstep _ _).2 ⟨hA _, hB _⟩
  | true, a :: r1, d :: r2, hlen, _, _, c, p₁, p₂, φ₁, φ₂, en, v => by
    simp only [zipBlocks, evB]
    have hstep : ∀ (e1 : RelEnv M a) (e2 : RelEnv M d),
        evB false (zipBlocks r1 r2) (fun B =>
          ((φ₁.liftProj (CtxProj.zipLeft (a :: r1) (d :: r2) hlen p₁)).conj
            (φ₂.liftProj (CtxProj.zipRight (a :: r1) (d :: r2) hlen p₂))).eval
            (flatBEnv (zipBlocks r1 r2) B
              (appRev (a ++ d) (joinRelEnv a d e1 e2) en)) v) ↔
        evB false r1 (fun B₁ =>
            φ₁.eval (flatBEnv r1 B₁ (appRev a e1 (p₁.proj en))) v) ∧
          evB false r2 (fun B₂ =>
            φ₂.eval (flatBEnv r2 B₂ (appRev d e2 (p₂.proj en))) v) :=
      fun e1 e2 => (eval_zipBlocks_conj false r1 r2 (Nat.succ.inj hlen) _ _ φ₁ φ₂ _ v).trans (by
        have h1 : ((CtxProj.liftRev a p₁).comp (CtxProj.liftAppendLeft a d c)).proj
            (appRev (a ++ d) (joinRelEnv a d e1 e2) en) =
            appRev a e1 (p₁.proj en) := by
          change (CtxProj.liftRev a p₁).proj ((CtxProj.liftAppendLeft a d c).proj _) = _
          rw [liftAppendLeft_proj, liftRev_ctxProj]
        have h2 : ((CtxProj.liftRev d p₂).comp (CtxProj.liftAppendRight a d c)).proj
            (appRev (a ++ d) (joinRelEnv a d e1 e2) en) =
            appRev d e2 (p₂.proj en) := by
          change (CtxProj.liftRev d p₂).proj ((CtxProj.liftAppendRight a d c).proj _) = _
          rw [liftAppendRight_proj, liftRev_ctxProj]
        rw [h1, h2])
    refine ⟨fun ⟨e12, he⟩ => ?_, fun ⟨⟨e1, h1⟩, ⟨e2, h2⟩⟩ =>
      ⟨joinRelEnv a d e1 e2, (hstep e1 e2).2 ⟨h1, h2⟩⟩⟩
    rw [← join_splitRelEnv a d e12] at he
    obtain ⟨h1, h2⟩ := (hstep _ _).1 he
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

private theorem zipBlocks_len : ∀ (b1 b2 : List (List ℕ)),
    b1.length = b2.length → (zipBlocks b1 b2).length = b1.length
  | [], [], _ => rfl
  | _ :: r1, _ :: r2, h => congrArg Nat.succ (zipBlocks_len r1 r2 (Nat.succ.inj h))

private theorem zipBlocks_pos : ∀ (b1 b2 : List (List ℕ)),
    b1.length = b2.length →
    (∀ bs ∈ b1, ∀ r ∈ bs, 0 < r) → (∀ bs ∈ b2, ∀ r ∈ bs, 0 < r) →
    ∀ bs ∈ zipBlocks b1 b2, ∀ r ∈ bs, 0 < r
  | [], [], _, _, _, _, h => False.elim (List.not_mem_nil h)
  | a :: r1, d :: r2, hlen, hp1, hp2, bs, hbs => by
    rcases List.mem_cons.1 hbs with rfl | hrest
    · intro r hr
      rcases List.mem_append.1 hr with h1 | h2
      · exact hp1 a List.mem_cons_self r h1
      · exact hp2 d List.mem_cons_self r h2
    · exact zipBlocks_pos r1 r2 (Nat.succ.inj hlen)
        (fun x hx => hp1 x (List.mem_cons_of_mem a hx))
        (fun x hx => hp2 x (List.mem_cons_of_mem d hx)) bs hrest

private theorem conjClosedBlockDef {m : ℕ} {b : Bool} {hctx : List ℕ}
    {P Q : ∀ {M : Type}, RelEnv M hctx → Prop}
    (hP : IsCBDef hctx b m P) (hQ : IsCBDef hctx b m Q) :
    IsCBDef hctx b m (fun henv => P henv ∧ Q henv) := by
  obtain ⟨b1, hl1, hp1, φ₁, hcl₁, hφ₁⟩ := hP
  obtain ⟨b2, hl2, hp2, φ₂, hcl₂, hφ₂⟩ := hQ
  have h12 : b1.length = b2.length := hl1.trans hl2.symm
  exact ⟨zipBlocks b1 b2, (zipBlocks_len b1 b2 h12).trans hl1,
    zipBlocks_pos b1 b2 h12 hp1 hp2,
    (φ₁.liftProj (CtxProj.zipLeft b1 b2 h12 (CtxProj.id hctx))).conj
      (φ₂.liftProj (CtxProj.zipRight b1 b2 h12 (CtxProj.id hctx))),
    ⟨⟨allVarsIn_liftProj _ φ₁ [] hcl₁, allVarsIn_liftProj _ φ₂ [] hcl₂, trivial⟩, trivial⟩,
    fun M henv v =>
      (eval_zipBlocks_conj b b1 b2 h12 (CtxProj.id hctx) (CtxProj.id hctx) φ₁ φ₂ henv v).trans
        (and_congr (hφ₁ M henv v) (hφ₂ M henv v))⟩

private def emptyBlocks : ℕ → List (List ℕ)
  | 0 => []
  | k + 1 => [] :: emptyBlocks k

private theorem padClosedBlockDef {hctx : List ℕ} {P : ∀ {M : Type}, RelEnv M hctx → Prop}
    (m : ℕ) (hP : IsCBDef hctx true 2 P) :
    IsCBDef hctx true (m + 2) P := by
  obtain ⟨bl, hlen, hpos, φ, hcl, hφ⟩ := hP
  have hctxEmpty : ∀ (k : ℕ) (c : List ℕ), bCtx (emptyBlocks k) c = c := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro c; exact ih c
  have hevEmpty : ∀ (k : ℕ) (b : Bool) {M : Type} (Q : Prop),
      evB b (emptyBlocks k) (fun _ : BlocksEnv M (emptyBlocks k) => Q) ↔ Q := by
    intro k; induction k with
    | zero => intros; exact Iff.rfl
    | succ k ih =>
      intro b M Q; cases b
      · exact ⟨fun h => (ih true Q).1 (h ⟨⟩), fun h _ => (ih true Q).2 h⟩
      · exact ⟨fun ⟨_, h⟩ => (ih false Q).1 h, fun h => ⟨⟨⟩, (ih false Q).2 h⟩⟩
  have hcat : ∀ (l : List (List ℕ)) (k : ℕ) (c : List ℕ),
      bCtx (l ++ emptyBlocks k) c = bCtx l c := by
    intro l; induction l with
    | nil => intro k c; exact hctxEmpty k c
    | cons a l ih => intro k c; exact ih k (revP a c)
  have hlenEq : (bl ++ emptyBlocks m).length = m + 2 := by
    have hem : ∀ k, (emptyBlocks k).length = k := fun k => by
      induction k with | zero => rfl | succ k ih => exact congrArg Nat.succ ih
    rw [List.length_append, hlen, hem, Nat.add_comm]
  have hcatEq := hcat bl m hctx
  have hclCast : ∀ {c₁ c₂ : List ℕ} (hc : c₁ = c₂) (ψ : NFO c₁),
      ψ.AllVarsIn [] → (hc ▸ ψ : NFO c₂).AllVarsIn [] := by
    intro _ _ hc _ h; cases hc; exact h
  refine ⟨bl ++ emptyBlocks m, hlenEq, ?_, hcatEq.symm ▸ φ,
    hclCast hcatEq.symm φ hcl, fun M henv v => ?_⟩
  · intro cs hcs r hr
    rcases List.mem_append.1 hcs with h1 | h2
    · exact hpos cs h1 r hr
    · have hem : ∀ k, ∀ x ∈ emptyBlocks k, x = ([] : List ℕ) := fun k => by
        induction k with
        | zero => intro _ h; exact False.elim (List.not_mem_nil h)
        | succ k ih =>
          intro x hx; exact (List.mem_cons.1 hx).elim id (ih x)
      rw [hem m cs h2] at hr
      exact False.elim (List.not_mem_nil hr)
  · have hcatEv : ∀ (l : List (List ℕ)) (b : Bool) (c : List ℕ)
        (ψ : NFO (bCtx l c)) (en : RelEnv M c),
        evB b (l ++ emptyBlocks m) (fun B =>
          ((hcat l m c).symm ▸ ψ : NFO (bCtx (l ++ emptyBlocks m) c)).eval
            (flatBEnv (l ++ emptyBlocks m) B en) v) ↔
        evB b l (fun B => ψ.eval (flatBEnv l B en) v) := by
      intro l; induction l with
      | nil =>
        intro b c ψ en
        have hfl : ∀ (k : ℕ) (B : BlocksEnv M (emptyBlocks k)),
            ((hctxEmpty k c).symm ▸ ψ : NFO (bCtx (emptyBlocks k) c)).eval
              (flatBEnv (emptyBlocks k) B en) v ↔ ψ.eval en v := by
          intro k; induction k with
          | zero => intro _; exact Iff.rfl
          | succ k ih => intro ⟨PUnit.unit, B⟩; exact ih B
        exact (evalBlocks_congr b (emptyBlocks m) (hfl m)).trans (hevEmpty m b _)
      | cons a l ih =>
        intro b c ψ en; cases b
        · exact forall_congr' fun ea => ih true (revP a c) ψ (appRev a ea en)
        · exact exists_congr fun ea => ih false (revP a c) ψ (appRev a ea en)
    exact (hcatEv bl true hctx φ henv).trans (hφ M henv v)

private def liftBlocksProj : (l : List (List ℕ)) → {c₁ c₂ : List ℕ} →
    CtxProj.{0} c₁ c₂ → CtxProj.{0} (bCtx l c₁) (bCtx l c₂)
  | [], _, _, q => q
  | a :: l, _, _, q => liftBlocksProj l (CtxProj.liftRev a q)

private theorem closeExistentialHeader {hctx : List ℕ} (hhpos : ∀ r ∈ hctx, 0 < r)
    {m : ℕ} {Pred : ∀ {M : Type}, RelEnv M hctx → Prop}
    (hP : IsCBDef hctx true (m + 1) Pred) :
    ∃ (blocks : List (List ℕ)),
      blocks.length = m + 1 ∧
      (∀ bs ∈ blocks, ∀ r ∈ bs, 0 < r) ∧
      ∃ (mat : NFO (bCtx blocks [])),
        ∀ (M : Type) [Nonempty M],
          evB true blocks (fun B =>
            ∀ d : M, mat.eval (flatBEnv blocks B (empEnv M))
              (fun _ => d)) ↔
          ∃ henv : RelEnv M hctx, Pred henv := by
  obtain ⟨bl, hlen, hpos, φ, hclφ, hφ⟩ := hP
  cases bl with
  | nil => exact False.elim (Nat.noConfusion hlen)
  | cons b0 rest =>
    have hrev : revP (hctx ++ b0) [] = revP b0 (revP hctx []) :=
      revPrepend_append hctx b0 []
    let pH : CtxProj.{0} hctx (revP hctx []) := CtxProj.ofRHead hctx []
    have hliftBl : ∀ (l : List (List ℕ)) {c₁ c₂ : List ℕ} (q : CtxProj.{0} c₁ c₂)
        {M : Type} (B : BlocksEnv M l) (en : RelEnv M c₂),
        (liftBlocksProj l q).proj (flatBEnv l B en) =
          flatBEnv l B (q.proj en) := by
      intro l; induction l with
      | nil => intro _ _ _ _ _ _; rfl
      | cons a l ih =>
        intro _ _ q M ⟨ea, B⟩ en
        exact (ih (CtxProj.liftRev a q) B (appRev a ea en)).trans
          (congrArg (flatBEnv l B) (liftRev_ctxProj a q ea en))
    let pFull : CtxProj.{0} (bCtx rest (revP b0 hctx))
        (bCtx rest (revP (hctx ++ b0) [])) :=
      reidxBCtx hrev.symm rest ▸ liftBlocksProj rest (CtxProj.liftRev b0 pH)
    refine ⟨(hctx ++ b0) :: rest, congrArg Nat.succ (Nat.succ.inj hlen), ?_,
      φ.liftProj pFull, fun M _ => ?_⟩
    · intro cs hcs r hr
      rcases List.mem_cons.1 hcs with rfl | hcs'
      · rcases List.mem_append.1 hr with h1 | h2
        · exact hhpos r h1
        · exact hpos b0 List.mem_cons_self r h2
      · exact hpos cs (List.mem_cons_of_mem b0 hcs') r hr
    · have d₀ : M := Classical.arbitrary M
      have hfl : ∀ (eh : RelEnv M hctx) (eb : RelEnv M b0) (B : BlocksEnv M rest) (d : M),
          (φ.liftProj pFull).eval (flatBEnv rest B
            (appRev (hctx ++ b0) (joinRelEnv hctx b0 eh eb) (empEnv M)))
            (fun _ => d) ↔
          φ.eval (flatBEnv rest B (appRev b0 eb eh)) (fun _ => d₀) := by
        intro eh eb B d
        refine (NFO.eval_liftProj pFull φ _ (fun _ => d)).trans ?_
        have h1 := appendRevEnv_join hctx b0 [] eh eb (empEnv M)
        have hcast : pFull.proj (flatBEnv rest B
            (appRev (hctx ++ b0) (joinRelEnv hctx b0 eh eb) ⟨⟩)) =
          (liftBlocksProj rest (CtxProj.liftRev b0 pH)).proj
            (flatBEnv rest B (hrev ▸
              appRev (hctx ++ b0) (joinRelEnv hctx b0 eh eb) ⟨⟩)) := by
          rw [← flatten_cast_eq hrev rest B]
          have hce : ∀ {c a b : List ℕ} (h : a = b)
              (q : CtxProj.{0} c (bCtx rest a))
              (X : RelEnv M (bCtx rest b)),
              (reidxBCtx h rest ▸ q).proj X = q.proj (reidxBCtx h.symm rest ▸ X) :=
            by intro _ _ _ h _ _; cases h; rfl
          exact hce hrev.symm (liftBlocksProj rest (CtxProj.liftRev b0 pH)) _
        rw [hcast, h1, hliftBl, liftRev_ctxProj, ofRevHead_appendRevEnv]
        exact allVars_congr _ φ [] hclφ (fun _ => d) (fun _ => d₀)
          fun _ h => False.elim (List.not_mem_nil h)
      simp only [evB]
      refine ⟨fun ⟨ehb, hB⟩ => ?_, fun ⟨eh, hPe⟩ => ?_⟩
      · let eh := splitRelEnvL hctx b0 ehb
        let eb := splitRelEnvR hctx b0 ehb
        rw [← join_splitRelEnv hctx b0 ehb] at hB
        refine ⟨eh, (hφ M eh (fun _ => d₀)).1 ⟨eb, ?_⟩⟩
        exact (evalBlocks_congr false rest fun B =>
          ⟨fun hall => (hfl eh eb B d₀).1 (hall d₀),
            fun hd d => (hfl eh eb B d).2 hd⟩).1 hB
      · obtain ⟨eb, hB⟩ := (hφ M eh (fun _ => d₀)).2 hPe
        refine ⟨joinRelEnv hctx b0 eh eb, ?_⟩
        exact (evalBlocks_congr false rest fun B =>
          ⟨fun hall => (hfl eh eb B d₀).1 (hall d₀),
            fun hd d => (hfl eh eb B d).2 hd⟩).2 hB

/-! ### Reflection Header Context and Internal Tarski Block Definitions -/

private theorem rLt {n k m : ℕ} (h : n - k = m + 1) : k < n := Nat.lt_of_sub_eq_succ h

private abbrev rHdr : List ℕ :=
  [1, 1, 2, 3, 2, 3, 3, 4, 3, 3, 4, 4]

private theorem reflHdrCtx_pos : ∀ r ∈ rHdr, 0 < r := by
  intro r hr
  simp only [rHdr, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem fin3_eq {α : Type*} (a b c : α) (f : Fin 3 → α)
    (h0 : f 0 = a) (h1 : f 1 = b) (h2 : f 2 = c) : f = ![a, b, c] :=
  funext fun i => Fin.cases h0 (fun j => Fin.cases h1
    (fun k => Fin.cases h2 (fun l => Fin.elim0 l) k) j) i

private theorem fin4_eq {α : Type*} (a b c d : α) (f : Fin 4 → α)
    (h0 : f 0 = a) (h1 : f 1 = b) (h2 : f 2 = c) (h3 : f 3 = d) : f = ![a, b, c, d] :=
  funext fun i => Fin.cases h0 (fun j => Fin.cases h1
    (fun k => Fin.cases h2 (fun l => Fin.cases h3 (fun m => Fin.elim0 m) l) k) j) i

private def closeNFO {ctx : List ℕ} (φ : NFO ctx) : NFO ctx :=
  .all 0 (fixZ [0] φ.protectZero)

private theorem closeNFO_allVarsIn {ctx : List ℕ} (φ : NFO ctx) : (closeNFO φ).AllVarsIn [] :=
  allVars_fixZ φ.protectZero [0] (List.mem_singleton.2 rfl)

private def RSpec {M : Type} (henv : RelEnv M rHdr) : Prop :=
  let Om : Set (Fin 1 → M) := henv.get ⟨0, rLt rfl⟩
  let Zr : Set (Fin 1 → M) := henv.get ⟨1, rLt rfl⟩
  let Sc : Set (Fin 2 → M) := henv.get ⟨2, rLt rfl⟩
  let NP : Set (Fin 3 → M) := henv.get ⟨3, rLt rfl⟩
  let Dr : Set (Fin 2 → M) := henv.get ⟨4, rLt rfl⟩
  let DInf : Set (Fin 3 → M) := henv.get ⟨5, rLt rfl⟩
  let Gam : Set (Fin 3 → M) := henv.get ⟨6, rLt rfl⟩
  let GamD : Set (Fin 4 → M) := henv.get ⟨7, rLt rfl⟩
  let MPi : Set (Fin 3 → M) := henv.get ⟨8, rLt rfl⟩
  let MIdx : Set (Fin 3 → M) := henv.get ⟨9, rLt rfl⟩
  let DPi : Set (Fin 4 → M) := henv.get ⟨10, rLt rfl⟩
  let DIdx : Set (Fin 4 → M) := henv.get ⟨11, rLt rfl⟩
  let DUnion (y : M) : Prop := ∃ a : M, ![a] ∈ Om ∧ ![a, y] ∈ Dr
  (∃ z : M, ![z] ∈ Zr ∧ ![z] ∈ Om ∧ ∀ y : M, ![y] ∈ Zr → y = z) ∧
  (∀ a : M, ![a] ∈ Om → ∃ b : M, ![b] ∈ Om ∧ ![a, b] ∈ Sc ∧ ∀ c : M, ![a, c] ∈ Sc → c = b) ∧
  (∀ a b : M, ![a] ∈ Om ∧ ![b] ∈ Zr → ![a, b] ∉ Sc) ∧
  (∀ a b c : M, ![a] ∈ Om ∧ ![b] ∈ Om ∧ ![a, c] ∈ Sc ∧ ![b, c] ∈ Sc → a = b) ∧
  (∀ Xr : Set (Fin 1 → M),
    ((∀ a : M, ![a] ∈ Zr → ![a] ∈ Xr) ∧
      (∀ a b : M, ![a] ∈ Om ∧ ![a] ∈ Xr ∧ ![a, b] ∈ Sc → ![b] ∈ Xr)) →
    ∀ a : M, ![a] ∈ Om → ![a] ∈ Xr) ∧
  (∀ a b : M, ![a] ∈ Om ∧ ![b] ∈ Om →
    ∃ c : M, ![c] ∈ Om ∧ ![a, b, c] ∈ NP ∧ ∀ d : M, ![a, b, d] ∈ NP → d = c) ∧
  (∀ z : M, ![z] ∈ Zr → ![z, z, z] ∈ NP) ∧
  (∀ z b sb c sc : M,
    ![z] ∈ Zr ∧ ![b] ∈ Om ∧ ![b, sb] ∈ Sc ∧ ![b, z, c] ∈ NP ∧ ![c, sc] ∈ Sc →
      ![z, sb, sc] ∈ NP) ∧
  (∀ a sa b sb c sc : M,
    ![a] ∈ Om ∧ ![b] ∈ Om ∧ ![a, sa] ∈ Sc ∧ ![b, sb] ∈ Sc ∧ ![a, sb, c] ∈ NP ∧ ![c, sc] ∈ Sc →
      ![sa, b, sc] ∈ NP) ∧
  (∀ k sk x : M, ![k] ∈ Om ∧ ![k, sk] ∈ Sc ∧ ![k, x] ∈ Dr → ![sk, x] ∈ Dr) ∧
  (∀ k x : M, ![k] ∈ Om ∧ ![k, x] ∈ Dr →
    ∃ y : M, ![k, y] ∈ Dr ∧ ![k, x, y] ∈ DInf ∧ ∀ z : M, ![k, x, z] ∈ DInf → z = y) ∧
  (∀ k x₁ x₂ y : M,
    ![k] ∈ Om ∧ ![k, x₁] ∈ Dr ∧ ![k, x₂] ∈ Dr ∧ ![k, x₁, y] ∈ DInf ∧ ![k, x₂, y] ∈ DInf →
      x₁ = x₂) ∧
  (∀ k : M, ![k] ∈ Om → ∃ y : M, ![k, y] ∈ Dr ∧ ∀ x : M, ![k, x] ∈ Dr → ![k, x, y] ∉ DInf) ∧
  (∀ Hr : Set (Fin 2 → M), ∀ k sk : M, ![k] ∈ Om ∧ ![k, sk] ∈ Sc →
    (∀ x : M, ![k, x] ∈ Dr → ∃ y : M, ![x, y] ∈ Hr ∧ ∀ z : M, ![x, z] ∈ Hr → z = y) →
      ∃ y : M, ![sk, y] ∈ Dr ∧ ∀ x : M, ![k, x] ∈ Dr → ![x, y] ∉ Hr) ∧
  (∀ x j : M, ![j] ∈ Om →
    ∃ y : M, DUnion y ∧ ![x, j, y] ∈ Gam ∧ ∀ z : M, ![x, j, z] ∈ Gam → z = y) ∧
  (∀ x₁ x₂ : M,
    (∀ j y : M, ![j] ∈ Om → (![x₁, j, y] ∈ Gam ↔ ![x₂, j, y] ∈ Gam)) → x₁ = x₂) ∧
  (∀ Gr : Set (Fin 2 → M),
    (∀ j : M, ![j] ∈ Om →
      ∃ y : M, DUnion y ∧ ![j, y] ∈ Gr ∧ ∀ z : M, ![j, z] ∈ Gr → z = y) →
    ∃ x : M, ∀ j y : M, ![j] ∈ Om → (![x, j, y] ∈ Gam ↔ ![j, y] ∈ Gr)) ∧
  (∀ k x j : M, ![k] ∈ Om ∧ ![k, x] ∈ Dr ∧ ![j] ∈ Om →
    ∃ y : M, ![k, y] ∈ Dr ∧ ![k, x, j, y] ∈ GamD ∧ ∀ z : M, ![k, x, j, z] ∈ GamD → z = y) ∧
  (∀ k x₁ x₂ : M, ![k] ∈ Om ∧ ![k, x₁] ∈ Dr ∧ ![k, x₂] ∈ Dr →
    (∀ j y : M, ![j] ∈ Om → (![k, x₁, j, y] ∈ GamD ↔ ![k, x₂, j, y] ∈ GamD)) → x₁ = x₂) ∧
  (∀ GDr : Set (Fin 2 → M), ∀ k : M, ![k] ∈ Om →
    (∀ j : M, ![j] ∈ Om →
      ∃ y : M, ![k, y] ∈ Dr ∧ ![j, y] ∈ GDr ∧ ∀ z : M, ![j, z] ∈ GDr → z = y) →
    ∃ x : M, ![k, x] ∈ Dr ∧ ∀ j y : M, ![j] ∈ Om → (![k, x, j, y] ∈ GamD ↔ ![j, y] ∈ GDr)) ∧
  (∀ a b : M, ∃ c : M, ![a, b, c] ∈ MPi ∧ ∀ d : M, ![a, b, d] ∈ MPi → d = c) ∧
  (∀ a₁ b₁ a₂ b₂ c : M, ![a₁, b₁, c] ∈ MPi ∧ ![a₂, b₂, c] ∈ MPi → a₁ = a₂ ∧ b₁ = b₂) ∧
  (∀ c : M, ∃ a b : M, ![a, b, c] ∈ MPi) ∧
  (∀ s i : M, ![i] ∈ Om → ∃ a : M, ![s, i, a] ∈ MIdx ∧ ∀ b : M, ![s, i, b] ∈ MIdx → b = a) ∧
  (∀ a b c z : M, ![a, b, c] ∈ MPi ∧ ![z] ∈ Zr → ![c, z, a] ∈ MIdx) ∧
  (∀ a b c i si d : M,
    ![a, b, c] ∈ MPi ∧ ![i] ∈ Om ∧ ![i, si] ∈ Sc ∧ ![b, i, d] ∈ MIdx → ![c, si, d] ∈ MIdx) ∧
  (∀ k a b : M, ![k] ∈ Om ∧ ![k, a] ∈ Dr ∧ ![k, b] ∈ Dr →
    ∃ c : M, ![k, c] ∈ Dr ∧ ![k, a, b, c] ∈ DPi ∧ ∀ d : M, ![k, a, b, d] ∈ DPi → d = c) ∧
  (∀ k a₁ b₁ a₂ b₂ c : M,
    ![k] ∈ Om ∧ ![k, a₁] ∈ Dr ∧ ![k, b₁] ∈ Dr ∧ ![k, a₂] ∈ Dr ∧ ![k, b₂] ∈ Dr ∧
      ![k, a₁, b₁, c] ∈ DPi ∧ ![k, a₂, b₂, c] ∈ DPi → a₁ = a₂ ∧ b₁ = b₂) ∧
  (∀ k c : M, ![k] ∈ Om ∧ ![k, c] ∈ Dr →
    ∃ a b : M, ![k, a] ∈ Dr ∧ ![k, b] ∈ Dr ∧ ![k, a, b, c] ∈ DPi) ∧
  (∀ k s i : M, ![k] ∈ Om ∧ ![k, s] ∈ Dr ∧ ![i] ∈ Om →
    ∃ a : M, ![k, a] ∈ Dr ∧ ![k, s, i, a] ∈ DIdx ∧ ∀ b : M, ![k, s, i, b] ∈ DIdx → b = a) ∧
  (∀ k a b c z : M,
    ![k] ∈ Om ∧ ![k, a] ∈ Dr ∧ ![k, b] ∈ Dr ∧ ![k, a, b, c] ∈ DPi ∧ ![z] ∈ Zr →
      ![k, c, z, a] ∈ DIdx) ∧
  (∀ k a b c i si d : M,
    ![k] ∈ Om ∧ ![k, a] ∈ Dr ∧ ![k, b] ∈ Dr ∧ ![k, a, b, c] ∈ DPi ∧
      ![i] ∈ Om ∧ ![i, si] ∈ Sc ∧ ![k, b, i, d] ∈ DIdx → ![k, c, si, d] ∈ DIdx)

private def IsNFOForm (ctx : List ℕ) (P : ∀ {M : Type}, RelEnv M ctx → (ℕ → M) → Prop) : Prop :=
  ∃ φ : NFO ctx, ∀ (M : Type) (E : RelEnv M ctx) (v : ℕ → M), φ.eval E v ↔ P E v

private theorem nfo_eq {ctx : List ℕ} (x y : ℕ) : IsNFOForm ctx (fun _ v => v x = v y) :=
  ⟨.eq x y, fun _ _ _ => Iff.rfl⟩

private theorem nfo_not {ctx : List ℕ} {P : ∀ {M : Type}, RelEnv M ctx → (ℕ → M) → Prop}
    (hP : IsNFOForm ctx P) : IsNFOForm ctx (fun E v => ¬ P E v) :=
  let ⟨φ, hφ⟩ := hP; ⟨φ.neg, fun M E v => (hφ M E v).not⟩

private theorem nfo_imp {ctx : List ℕ} {P Q : ∀ {M : Type}, RelEnv M ctx → (ℕ → M) → Prop}
    (hP : IsNFOForm ctx P) (hQ : IsNFOForm ctx Q) :
    IsNFOForm ctx (fun E v => P E v → Q E v) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨.imp φ ψ, fun M E v => imp_congr (hφ M E v) (hψ M E v)⟩

private theorem nfo_and {ctx : List ℕ} {P Q : ∀ {M : Type}, RelEnv M ctx → (ℕ → M) → Prop}
    (hP : IsNFOForm ctx P) (hQ : IsNFOForm ctx Q) :
    IsNFOForm ctx (fun E v => P E v ∧ Q E v) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨φ.conj ψ, fun M E v => (NFO.eval_conj E φ ψ v).trans (and_congr (hφ M E v) (hψ M E v))⟩

private theorem nfo_or {ctx : List ℕ} {P Q : ∀ {M : Type}, RelEnv M ctx → (ℕ → M) → Prop}
    (hP : IsNFOForm ctx P) (hQ : IsNFOForm ctx Q) :
    IsNFOForm ctx (fun E v => P E v ∨ Q E v) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨φ.disj ψ, fun M E v => (NFO.eval_disj E φ ψ v).trans (or_congr (hφ M E v) (hψ M E v))⟩

private theorem nfo_iff {ctx : List ℕ} {P Q : ∀ {M : Type}, RelEnv M ctx → (ℕ → M) → Prop}
    (hP : IsNFOForm ctx P) (hQ : IsNFOForm ctx Q) :
    IsNFOForm ctx (fun E v => P E v ↔ Q E v) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨φ.iff ψ, fun M E v => (NFO.eval_iff E φ ψ v).trans (iff_congr (hφ M E v) (hψ M E v))⟩

private def IsNatAt {M : Type} (Zr : Set (Fin 1 → M)) (Sc : Set (Fin 2 → M)) : ℕ → M → Prop
  | 0, a => ![a] ∈ Zr
  | c + 1, a => ∃ b : M, IsNatAt Zr Sc c b ∧ ![b, a] ∈ Sc

private theorem nfo_ex {ctx : List ℕ} (x : ℕ)
    {P : ∀ {M : Type}, RelEnv M ctx → (ℕ → M) → M → Prop}
    (hP : IsNFOForm ctx (fun E v => P E v (v x)))
    (hind : ∀ {M : Type} (E : RelEnv M ctx) (v : ℕ → M) (a : M),
      P E (Function.update v x a) a ↔ P E v a := by
        intro _ _ _ _
        first | exact Iff.rfl | simp [Function.update] | simp [IsNatAt, Function.update]) :
    IsNFOForm ctx (fun E v => ∃ a, P E v a) :=
  let ⟨φ, hφ⟩ := hP
  ⟨φ.ex x, fun M E v => (NFO.eval_ex E x φ v).trans (exists_congr fun a =>
    (hφ M E (Function.update v x a)).trans (by
      have hu : Function.update v x a x = a := Function.update_self x a v
      exact (Iff.of_eq (congrArg (P E (Function.update v x a)) hu)).trans (hind E v a)))⟩

private theorem nfo_all0 {ctx : List ℕ} (x : ℕ)
    {Q : ∀ {M : Type}, RelEnv M ctx → (ℕ → M) → Prop} (hQ : IsNFOForm ctx Q) :
    IsNFOForm ctx (fun E v => ∀ a, Q E (Function.update v x a)) :=
  let ⟨φ, hφ⟩ := hQ; ⟨.all x φ, fun M E v => forall_congr' fun a => hφ M E (Function.update v x a)⟩

private theorem nfo_ex0 {ctx : List ℕ} (x : ℕ)
    {Q : ∀ {M : Type}, RelEnv M ctx → (ℕ → M) → Prop} (hQ : IsNFOForm ctx Q) :
    IsNFOForm ctx (fun E v => ∃ a, Q E (Function.update v x a)) :=
  let ⟨φ, hφ⟩ := hQ
  ⟨φ.ex x, fun M E v => (NFO.eval_ex E x φ v).trans (exists_congr
    fun a => hφ M E (Function.update v x a))⟩

private theorem nfo_finOr {ctx : List ℕ} :
    ∀ (k : ℕ) {P : Fin k → ∀ {M : Type}, RelEnv M ctx → (ℕ → M) → Prop},
      (∀ t : Fin k, IsNFOForm ctx (P t)) →
      IsNFOForm ctx (fun E v => ∃ t : Fin k, P t E v)
  | 0, _, _ => ⟨.falsum, fun _ _ _ => ⟨False.elim, fun ⟨t, _⟩ => Fin.elim0 t⟩⟩
  | k + 1, P, hP => by
    obtain ⟨φ₀, hφ₀⟩ := hP 0
    obtain ⟨φr, hφr⟩ := nfo_finOr k (P := fun t {M} E v => P t.succ E v) (fun t => hP t.succ)
    refine ⟨φ₀.disj φr, fun M E v => (NFO.eval_disj E φ₀ φr v).trans ?_⟩
    rw [hφ₀ M E v, hφr M E v]
    exact ⟨fun h => h.elim (fun h0 => ⟨0, h0⟩) (fun ⟨t, ht⟩ => ⟨t.succ, ht⟩),
      fun ⟨t, ht⟩ => Fin.cases (motive := fun t => P t E v → P 0 E v ∨ ∃ s : Fin k, P s.succ E v)
        (fun h0 => Or.inl h0) (fun s hs => Or.inr ⟨s, hs⟩) t ht⟩

private theorem nfo_rel1 {sub ctx : List ℕ} (p : CtxProj.{0} sub ctx) (j : Fin sub.length)
    (hj : sub.get j = 1) (x : ℕ) :
    IsNFOForm ctx (fun E v => ![v x] ∈ (hj ▸ (p.proj E).get j : Set (Fin 1 → _))) :=
  ⟨p.atom j (fun i => ![x] (Fin.cast hj i)), fun _ E v => (p.eval_atom j _ E v).trans (by
    have hcast : ∀ {M : Type} {k : ℕ} (hk : k = 1) (S : Set (Fin k → M)) (f : Fin 1 → M),
        (fun i : Fin k => f (Fin.cast hk i)) ∈ S ↔
          f ∈ (hk ▸ S : Set (Fin 1 → M)) := by
      intro _ _ hk _ _; cases hk; exact Iff.rfl
    exact (hcast hj ((p.proj E).get j) (fun i => v (![x] i))).trans
      (Iff.of_eq (congrArg (· ∈ (hj ▸ (p.proj E).get j : Set (Fin 1 → _)))
        (fin1_eq _ _ rfl))))⟩

private theorem nfo_rel2 {sub ctx : List ℕ} (p : CtxProj.{0} sub ctx) (j : Fin sub.length)
    (hj : sub.get j = 2) (x y : ℕ) :
    IsNFOForm ctx (fun E v => ![v x, v y] ∈ (hj ▸ (p.proj E).get j : Set (Fin 2 → _))) :=
  ⟨p.atom j (fun i => ![x, y] (Fin.cast hj i)), fun _ E v => (p.eval_atom j _ E v).trans (by
    have hcast : ∀ {M : Type} {k : ℕ} (hk : k = 2) (S : Set (Fin k → M))
        (f : Fin 2 → M),
        (fun i : Fin k => f (Fin.cast hk i)) ∈ S ↔
          f ∈ (hk ▸ S : Set (Fin 2 → M)) := by
      intro _ _ hk _ _; cases hk; exact Iff.rfl
    exact (hcast hj ((p.proj E).get j) (fun i => v (![x, y] i))).trans
      (Iff.of_eq (congrArg (· ∈ (hj ▸ (p.proj E).get j : Set (Fin 2 → _)))
        (fin2_eq _ _ _ rfl rfl))))⟩

private theorem nfo_rel3 {sub ctx : List ℕ} (p : CtxProj.{0} sub ctx) (j : Fin sub.length)
    (hj : sub.get j = 3) (x y z : ℕ) :
    IsNFOForm ctx (fun E v => ![v x, v y, v z] ∈ (hj ▸ (p.proj E).get j : Set (Fin 3 → _))) :=
  ⟨p.atom j (fun i => ![x, y, z] (Fin.cast hj i)), fun _ E v => (p.eval_atom j _ E v).trans (by
    have hcast : ∀ {M : Type} {k : ℕ} (hk : k = 3) (S : Set (Fin k → M))
        (f : Fin 3 → M),
        (fun i : Fin k => f (Fin.cast hk i)) ∈ S ↔
          f ∈ (hk ▸ S : Set (Fin 3 → M)) := by
      intro _ _ hk _ _; cases hk; exact Iff.rfl
    exact (hcast hj ((p.proj E).get j) (fun i => v (![x, y, z] i))).trans
      (Iff.of_eq (congrArg (· ∈ (hj ▸ (p.proj E).get j : Set (Fin 3 → _)))
        (fin3_eq _ _ _ _ rfl rfl rfl))))⟩

private theorem nfo_rel4 {sub ctx : List ℕ} (p : CtxProj.{0} sub ctx) (j : Fin sub.length)
    (hj : sub.get j = 4) (x y z q : ℕ) :
    IsNFOForm ctx
      (fun E v => ![v x, v y, v z, v q] ∈ (hj ▸ (p.proj E).get j : Set (Fin 4 → _))) :=
  ⟨p.atom j (fun i => ![x, y, z, q] (Fin.cast hj i)), fun _ E v => (p.eval_atom j _ E v).trans (by
    have hcast : ∀ {M : Type} {k : ℕ} (hk : k = 4) (S : Set (Fin k → M))
        (f : Fin 4 → M),
        (fun i : Fin k => f (Fin.cast hk i)) ∈ S ↔
          f ∈ (hk ▸ S : Set (Fin 4 → M)) := by
      intro _ _ hk _ _; cases hk; exact Iff.rfl
    exact (hcast hj ((p.proj E).get j) (fun i => v (![x, y, z, q] i))).trans
      (Iff.of_eq (congrArg (· ∈ (hj ▸ (p.proj E).get j : Set (Fin 4 → _)))
        (fin4_eq _ _ _ _ _ rfl rfl rfl rfl))))⟩

private theorem nfo_isNatAt {ctx : List ℕ} (pH : CtxProj.{0} rHdr ctx) :
    ∀ (c : ℕ) (x off : ℕ), x < off →
      IsNFOForm ctx (fun E v =>
        IsNatAt ((pH.proj E).get ⟨1, rLt rfl⟩)
          ((pH.proj E).get ⟨2, rLt rfl⟩) c (v x))
  | 0, x, _, _ => nfo_rel1 pH ⟨1, rLt rfl⟩ rfl x
  | c + 1, x, off, hx =>
    nfo_ex off
      (nfo_and (nfo_isNatAt pH c off (off + 1) (Nat.lt_succ_self off))
        (nfo_rel2 pH ⟨2, rLt rfl⟩ rfl off x))
      (fun _ v a => by rw [Function.update_of_ne (ne_of_lt hx)])

private theorem rSpec_closedDef :
    IsCBDef rHdr true 2 RSpec := by
  let blocks : List (List ℕ) := [[], [1, 2, 2, 2]]
  let full := bCtx blocks rHdr
  let pH : CtxProj.{0} rHdr full := CtxProj.ofBBase blocks rHdr
  let pA : CtxProj.{0} [1, 2, 2, 2] full :=
    CtxProj.ofBHead [1, 2, 2, 2] [] (revP [] rHdr)
  let rOm := fun x => nfo_rel1 pH ⟨0, rLt rfl⟩ rfl x
  let rZr := fun x => nfo_rel1 pH ⟨1, rLt rfl⟩ rfl x
  let rSc := fun x y => nfo_rel2 pH ⟨2, rLt rfl⟩ rfl x y
  let rNP := fun x y z => nfo_rel3 pH ⟨3, rLt rfl⟩ rfl x y z
  let rDr := fun x y => nfo_rel2 pH ⟨4, rLt rfl⟩ rfl x y
  let rDI := fun x y z => nfo_rel3 pH ⟨5, rLt rfl⟩ rfl x y z
  let rGm := fun x y z => nfo_rel3 pH ⟨6, rLt rfl⟩ rfl x y z
  let rGD := fun x y z q => nfo_rel4 pH ⟨7, rLt rfl⟩ rfl x y z q
  let rMP := fun x y z => nfo_rel3 pH ⟨8, rLt rfl⟩ rfl x y z
  let rMI := fun x y z => nfo_rel3 pH ⟨9, rLt rfl⟩ rfl x y z
  let rDP := fun x y z q => nfo_rel4 pH ⟨10, rLt rfl⟩ rfl x y z q
  let rDX := fun x y z q => nfo_rel4 pH ⟨11, rLt rfl⟩ rfl x y z q
  let rXr := fun x => nfo_rel1 pA ⟨0, rLt rfl⟩ rfl x
  let rHr := fun x y => nfo_rel2 pA ⟨1, rLt rfl⟩ rfl x y
  let rGr := fun x y => nfo_rel2 pA ⟨2, rLt rfl⟩ rfl x y
  let rGDr := fun x y => nfo_rel2 pA ⟨3, rLt rfl⟩ rfl x y
  have rDU : ∀ (y aux : ℕ), y ≠ aux → IsNFOForm full (fun E v =>
      ∃ a, ![a] ∈ (pH.proj E).get ⟨0, rLt rfl⟩ ∧
        ![a, v y] ∈ (pH.proj E).get ⟨4, rLt rfl⟩) := fun y aux hne =>
    let ⟨f, hf⟩ := nfo_ex0 aux (nfo_and (rOm aux) (rDr aux y))
    ⟨f, fun M E v => (hf M E v).trans (by simp only [Function.update_self,
      Function.update_of_ne hne])⟩
  have c1 : IsNFOForm full (fun E _ =>
      ∃ z, ![z] ∈ (pH.proj E).get ⟨1, rLt rfl⟩ ∧
        ![z] ∈ (pH.proj E).get ⟨0, rLt rfl⟩ ∧
        ∀ b, ![b] ∈ (pH.proj E).get ⟨1, rLt rfl⟩ → b = z) :=
    let ⟨f, hf⟩ := nfo_ex0 1 (nfo_and (rZr 1) (nfo_and (rOm 1)
      (nfo_all0 2 (nfo_imp (rZr 2) (nfo_eq 2 1)))))
    ⟨f, fun M E v => (hf M E v).trans (by simp only [Function.update_self, Function.update_of_ne,
      ne_eq, not_false_eq_true, Nat.reduceEqDiff])⟩
  have c2 : IsNFOForm full (fun E _ =>
      ∀ a, ![a] ∈ (pH.proj E).get ⟨0, rLt rfl⟩ →
        ∃ b, ![b] ∈ (pH.proj E).get ⟨0, rLt rfl⟩ ∧
          ![a, b] ∈ (pH.proj E).get ⟨2, rLt rfl⟩ ∧
          ∀ c, ![a, c] ∈ (pH.proj E).get ⟨2, rLt rfl⟩ → c = b) :=
    let ⟨f, hf⟩ := nfo_all0 1 (nfo_imp (rOm 1) (nfo_ex0 2 (nfo_and (rOm 2) (nfo_and (rSc 1 2)
      (nfo_all0 3 (nfo_imp (rSc 1 3) (nfo_eq 3 2)))))))
    ⟨f, fun M E v => (hf M E v).trans (by
      simp only [Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true,
        Nat.reduceEqDiff])⟩
  have c3 := nfo_all0 1 (nfo_all0 2 (nfo_imp (nfo_and (rOm 1) (rZr 2)) (nfo_not (rSc 1 2))))
  have c4 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rOm 2) (nfo_and (rSc 1 3) (rSc 2 3)))) (nfo_eq 1 2))))
  have c5 := nfo_imp (nfo_and
    (nfo_all0 1 (nfo_imp (rZr 1) (rXr 1)))
    (nfo_all0 1 (nfo_all0 2 (nfo_imp (nfo_and (rOm 1) (nfo_and (rXr 1) (rSc 1 2))) (rXr 2)))))
    (nfo_all0 1 (nfo_imp (rOm 1) (rXr 1)))
  have c6 := nfo_all0 1 (nfo_all0 2 (nfo_imp (nfo_and (rOm 1) (rOm 2))
    (nfo_ex0 3 (nfo_and (rOm 3) (nfo_and (rNP 1 2 3)
      (nfo_all0 4 (nfo_imp (rNP 1 2 4) (nfo_eq 4 3))))))))
  have c7 := nfo_all0 1 (nfo_imp (rZr 1) (rNP 1 1 1))
  have c8 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3 (nfo_all0 4 (nfo_all0 5
    (nfo_imp (nfo_and (rZr 1) (nfo_and (rOm 2) (nfo_and (rSc 2 3)
      (nfo_and (rNP 2 1 4) (rSc 4 5))))) (rNP 1 3 5))))))
  have c9 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3 (nfo_all0 4 (nfo_all0 5 (nfo_all0 6
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rOm 3) (nfo_and (rSc 1 2) (nfo_and (rSc 3 4)
      (nfo_and (rNP 1 4 5) (rSc 5 6)))))) (rNP 2 3 6)))))))
  have c10 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rSc 1 2) (rDr 1 3))) (rDr 2 3))))
  have c11 := nfo_all0 1 (nfo_all0 2 (nfo_imp (nfo_and (rOm 1) (rDr 1 2))
    (nfo_ex0 3 (nfo_and (rDr 1 3) (nfo_and (rDI 1 2 3)
      (nfo_all0 4 (nfo_imp (rDI 1 2 4) (nfo_eq 4 3))))))))
  have c12 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3 (nfo_all0 4
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rDr 1 2) (nfo_and (rDr 1 3)
      (nfo_and (rDI 1 2 4) (rDI 1 3 4))))) (nfo_eq 2 3)))))
  have c13 := nfo_all0 1 (nfo_imp (rOm 1) (nfo_ex0 2 (nfo_and (rDr 1 2)
    (nfo_all0 3 (nfo_imp (rDr 1 3) (nfo_not (rDI 1 3 2)))))))
  have c14 := nfo_all0 1 (nfo_all0 2 (nfo_imp (nfo_and (rOm 1) (rSc 1 2))
    (nfo_imp
      (nfo_all0 3 (nfo_imp (rDr 1 3) (nfo_ex0 4 (nfo_and (rHr 3 4)
        (nfo_all0 5 (nfo_imp (rHr 3 5) (nfo_eq 5 4)))))))
      (nfo_ex0 4 (nfo_and (rDr 2 4)
        (nfo_all0 3 (nfo_imp (rDr 1 3) (nfo_not (rHr 3 4)))
         ))))))
  have c15 := nfo_all0 1 (nfo_all0 2 (nfo_imp (rOm 2)
    (nfo_ex0 3 (nfo_and (rDU 3 9 (by omega)) (nfo_and (rGm 1 2 3)
      (nfo_all0 4 (nfo_imp (rGm 1 2 4) (nfo_eq 4 3))))))))
  have c16 := nfo_all0 1 (nfo_all0 2 (nfo_imp
    (nfo_all0 3 (nfo_all0 4 (nfo_imp (rOm 3) (nfo_iff (rGm 1 3 4) (rGm 2 3 4)))))
    (nfo_eq 1 2)))
  have c17 := nfo_imp
    (nfo_all0 1 (nfo_imp (rOm 1) (nfo_ex0 2 (nfo_and (rDU 2 9 (by omega)) (nfo_and (rGr 1 2)
      (nfo_all0 3 (nfo_imp (rGr 1 3) (nfo_eq 3 2))))))))
    (nfo_ex0 1 (nfo_all0 2 (nfo_all0 3 (nfo_imp (rOm 2) (nfo_iff (rGm 1 2 3) (rGr 2 3))))))
  have c18 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rDr 1 2) (rOm 3)))
      (nfo_ex0 4 (nfo_and (rDr 1 4) (nfo_and (rGD 1 2 3 4)
        (nfo_all0 5 (nfo_imp (rGD 1 2 3 5) (nfo_eq 5 4)))))))))
  have c19 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rDr 1 2) (rDr 1 3)))
      (nfo_imp (nfo_all0 4 (nfo_all0 5 (nfo_imp (rOm 4) (nfo_iff (rGD 1 2 4 5) (rGD 1 3 4 5)))))
        (nfo_eq 2 3)))))
  have c20 := nfo_all0 1 (nfo_imp (rOm 1) (nfo_imp
    (nfo_all0 2 (nfo_imp (rOm 2) (nfo_ex0 3 (nfo_and (rDr 1 3) (nfo_and (rGDr 2 3)
      (nfo_all0 4 (nfo_imp (rGDr 2 4) (nfo_eq 4 3))))))))
    (nfo_ex0 2 (nfo_and (rDr 1 2) (nfo_all0 3 (nfo_all0 4
      (nfo_imp (rOm 3) (nfo_iff (rGD 1 2 3 4) (rGDr 3 4)))))))))
  have c21 := nfo_all0 1 (nfo_all0 2 (nfo_ex0 3 (nfo_and (rMP 1 2 3)
    (nfo_all0 4 (nfo_imp (rMP 1 2 4) (nfo_eq 4 3))))))
  have c22 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3 (nfo_all0 4 (nfo_all0 5
    (nfo_imp (nfo_and (rMP 1 2 5) (rMP 3 4 5)) (nfo_and (nfo_eq 1 3) (nfo_eq 2 4)))))))
  have c23 := nfo_all0 1 (nfo_ex0 2 (nfo_ex0 3 (rMP 2 3 1)))
  have c24 := nfo_all0 1 (nfo_all0 2 (nfo_imp (rOm 2) (nfo_ex0 3 (nfo_and (rMI 1 2 3)
    (nfo_all0 4 (nfo_imp (rMI 1 2 4) (nfo_eq 4 3)))))))
  have c25 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3 (nfo_all0 4
    (nfo_imp (nfo_and (rMP 1 2 3) (rZr 4)) (rMI 3 4 1)))))
  have c26 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3 (nfo_all0 4 (nfo_all0 5 (nfo_all0 6
    (nfo_imp (nfo_and (rMP 1 2 3) (nfo_and (rOm 4) (nfo_and (rSc 4 5) (rMI 2 4 6))))
      (rMI 3 5 6)))))))
  have c27 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rDr 1 2) (rDr 1 3)))
      (nfo_ex0 4 (nfo_and (rDr 1 4) (nfo_and (rDP 1 2 3 4)
        (nfo_all0 5 (nfo_imp (rDP 1 2 3 5) (nfo_eq 5 4)))))))))
  have c28 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3 (nfo_all0 4 (nfo_all0 5 (nfo_all0 6
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rDr 1 2) (nfo_and (rDr 1 3) (nfo_and (rDr 1 4)
      (nfo_and (rDr 1 5) (nfo_and (rDP 1 2 3 6) (rDP 1 4 5 6)))))))
      (nfo_and (nfo_eq 2 4) (nfo_eq 3 5))))))))
  have c29 := nfo_all0 1 (nfo_all0 2 (nfo_imp (nfo_and (rOm 1) (rDr 1 2))
    (nfo_ex0 3 (nfo_ex0 4 (nfo_and (rDr 1 3) (nfo_and (rDr 1 4) (rDP 1 3 4 2)))))))
  have c30 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rDr 1 2) (rOm 3)))
      (nfo_ex0 4 (nfo_and (rDr 1 4) (nfo_and (rDX 1 2 3 4)
        (nfo_all0 5 (nfo_imp (rDX 1 2 3 5) (nfo_eq 5 4)))))))))
  have c31 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3 (nfo_all0 4 (nfo_all0 5
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rDr 1 2) (nfo_and (rDr 1 3)
      (nfo_and (rDP 1 2 3 4) (rZr 5))))) (rDX 1 4 5 2))))))
  have c32 := nfo_all0 1 (nfo_all0 2 (nfo_all0 3 (nfo_all0 4 (nfo_all0 5 (nfo_all0 6 (nfo_all0 7
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rDr 1 2) (nfo_and (rDr 1 3) (nfo_and (rDP 1 2 3 4)
      (nfo_and (rOm 5) (nfo_and (rSc 5 6) (rDX 1 3 5 7))))))) (rDX 1 4 6 7))))))))
  have cAll := nfo_and c1 (nfo_and c2 (nfo_and c3 (nfo_and c4 (nfo_and c5 (nfo_and c6
    (nfo_and c7 (nfo_and c8 (nfo_and c9 (nfo_and c10 (nfo_and c11 (nfo_and c12 (nfo_and c13
      (nfo_and c14 (nfo_and c15 (nfo_and c16 (nfo_and c17 (nfo_and c18 (nfo_and c19
        (nfo_and c20 (nfo_and c21 (nfo_and c22 (nfo_and c23 (nfo_and c24 (nfo_and c25
          (nfo_and c26 (nfo_and c27 (nfo_and c28 (nfo_and c29 (nfo_and c30
            (nfo_and c31 c32))))))))))))))))))))))))))))))
  obtain ⟨φ, hφ⟩ := cAll
  refine ⟨blocks, rfl, ?_, closeNFO φ, closeNFO_allVarsIn φ, fun M henv v => ?_⟩
  · intro cs hcs r hr
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hcs
    rcases hcs with rfl | rfl
    · exact False.elim (List.not_mem_nil hr)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> omega
  · have hfix : ∀ (E : RelEnv M full) (u : ℕ → M),
        (closeNFO φ).eval E u ↔ ∀ a : M, φ.eval E (fun _ => a) := fun E u =>
      forall_congr' fun a =>
        (eval_fixFreeToZero [0] E φ.protectZero φ.protectZero_noBindZero _).trans (by
          have hv : (fun x => if x ∈ ([0] : List ℕ) then Function.update u 0 a x
              else Function.update u 0 a 0) = fun _ => a := funext fun x => by
            by_cases hx : x ∈ ([0] : List ℕ)
            · rw [if_pos hx, List.mem_singleton.1 hx, Function.update_self]
            · rw [if_neg hx, Function.update_self]
          rw [hv]; exact (NFO.eval_protectZero E φ (fun _ => a)).trans
            (Iff.of_eq (congrArg (φ.eval E) (funext fun _ => by split_ifs <;> rfl))))
    change (∃ u0 : RelEnv M [], ∀ A : RelEnv M [1, 2, 2, 2],
      (closeNFO φ).eval (flatBEnv blocks (u0, (A, PUnit.unit)) henv) v) ↔ _
    have hE : ∀ (Xr : Set (Fin 1 → M)) (Hr Gr GDr : Set (Fin 2 → M)),
        (CtxProj.ofBBase blocks rHdr).proj (flatBEnv blocks
          (PUnit.unit, ((Xr, (Hr, (Gr, (GDr, PUnit.unit)))), PUnit.unit)) henv) = henv ∧
        (CtxProj.ofBHead [1, 2, 2, 2] [] (revP [] rHdr)).proj
          (flatBEnv blocks
            (PUnit.unit, ((Xr, (Hr, (Gr, (GDr, PUnit.unit)))), PUnit.unit)) henv) =
          (Xr, (Hr, (Gr, (GDr, PUnit.unit)))) := fun Xr Hr Gr GDr =>
      ⟨ofBlocksBase_flatten blocks rHdr _ henv,
        ofBlocksHead_flatten [1, 2, 2, 2] [] rHdr _ PUnit.unit henv⟩
    refine ⟨fun ⟨⟨⟩, hall⟩ => ?_,
      fun hspec => ⟨PUnit.unit, fun ⟨Xr, ⟨Hr, ⟨Gr, ⟨GDr, ⟨⟩⟩⟩⟩⟩ => ?_⟩⟩
    · have inst : ∀ (Xr : Set (Fin 1 → M)) (Hr Gr GDr : Set (Fin 2 → M)), _ :=
        fun Xr Hr Gr GDr => by
          have hh := (hfix _ v).1 (hall (Xr, (Hr, (Gr, (GDr, ⟨⟩))))) (v 0)
          have hr := (hφ M _ (fun _ => v 0)).1 hh
          have ⟨hE1, hE2⟩ := hE Xr Hr Gr GDr
          simp only [Function.update_self, Function.update_of_ne, ne_eq,
            not_false_eq_true, Nat.reduceEqDiff] at hr
          dsimp only [pH, pA] at hr
          rw [hE1, hE2] at hr
          dsimp only [RelEnv.get] at hr
          exact hr
      rcases inst Set.univ ∅ ∅ ∅ with ⟨b1, b2, b3, b4, _, b6, b7, b8, b9, b10, b11, b12,
        b13, _, b15, b16, _, b18, b19, _, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30,
        b31, b32⟩
      exact ⟨b1, b2, b3, b4, fun Xr => (inst Xr ∅ ∅ ∅).2.2.2.2.1, b6, b7, b8, b9, b10, b11,
        b12, b13, fun Hr => (inst Set.univ Hr ∅ ∅).2.2.2.2.2.2.2.2.2.2.2.2.2.1, b15, b16,
        fun Gr => (inst Set.univ ∅ Gr ∅).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b18, b19,
        fun GDr => (inst Set.univ ∅ ∅ GDr).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32⟩
    · refine (hfix _ v).2 fun a => (hφ M _ (fun _ => a)).2 ?_
      have ⟨hE1, hE2⟩ := hE Xr Hr Gr GDr
      simp only [Function.update_self, Function.update_of_ne, ne_eq,
        not_false_eq_true, Nat.reduceEqDiff]
      dsimp only [pH, pA]
      rw [hE1, hE2]
      dsimp only [RelEnv.get]
      dsimp only [RSpec] at hspec
      rcases hspec with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16,
        s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32⟩
      exact ⟨s1, s2, s3, s4, s5 Xr, s6, s7, s8, s9, s10, s11, s12, s13, s14 Hr, s15, s16,
        s17 Gr, s18, s19, s20 GDr, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32⟩

private def RelTarskiMClause {M : Type} (henv : RelEnv M rHdr) (k : ℕ)
    (U : Fin k → Set (Fin 1 → M)) (Sat : Set (Fin 2 → M)) (f s : M) : Prop :=
  let Om := henv.get ⟨0, rLt rfl⟩; let Zr := henv.get ⟨1, rLt rfl⟩
  let Sc := henv.get ⟨2, rLt rfl⟩; let NP := henv.get ⟨3, rLt rfl⟩
  let MPi := henv.get ⟨8, rLt rfl⟩; let MIdx := henv.get ⟨9, rLt rfl⟩
  (∃ t0 x y p a : M, IsNatAt Zr Sc 0 t0 ∧ ![x] ∈ Om ∧ ![y] ∈ Om ∧
    ![x, y, p] ∈ NP ∧ ![t0, p, f] ∈ NP ∧ ![s, x, a] ∈ MIdx ∧ ![s, y, a] ∈ MIdx) ∨
  (∃ t : Fin k, ∃ t1 tc x p a : M, IsNatAt Zr Sc 1 t1 ∧ IsNatAt Zr Sc t.1 tc ∧
    ![x] ∈ Om ∧ ![tc, x, p] ∈ NP ∧ ![t1, p, f] ∈ NP ∧ ![s, x, a] ∈ MIdx ∧ ![a] ∈ U t) ∨
  (∃ t2 x y z p1 p2 a b c : M, IsNatAt Zr Sc 2 t2 ∧ ![x] ∈ Om ∧ ![y] ∈ Om ∧ ![z] ∈ Om ∧
    ![y, z, p1] ∈ NP ∧ ![x, p1, p2] ∈ NP ∧ ![t2, p2, f] ∈ NP ∧
    ![s, x, a] ∈ MIdx ∧ ![s, y, b] ∈ MIdx ∧ ![s, z, c] ∈ MIdx ∧ ![a, b, c] ∈ MPi) ∨
  (∃ t3 g : M, IsNatAt Zr Sc 3 t3 ∧ ![g] ∈ Om ∧ ![t3, g, f] ∈ NP ∧ ![g, s] ∉ Sat) ∨
  (∃ t4 g q p : M, IsNatAt Zr Sc 4 t4 ∧ ![g] ∈ Om ∧ ![q] ∈ Om ∧
    ![g, q, p] ∈ NP ∧ ![t4, p, f] ∈ NP ∧ ![g, s] ∈ Sat ∧ ![q, s] ∈ Sat) ∨
  (∃ t5 x g p s' : M, IsNatAt Zr Sc 5 t5 ∧ ![x] ∈ Om ∧ ![g] ∈ Om ∧
    ![x, g, p] ∈ NP ∧ ![t5, p, f] ∈ NP ∧
    (∀ j a : M, ![j] ∈ Om ∧ j ≠ x ∧ ![s, j, a] ∈ MIdx → ![s', j, a] ∈ MIdx) ∧ ![g, s'] ∈ Sat)

private def RelTarskiM {M : Type} (henv : RelEnv M rHdr) (k : ℕ)
    (U : Fin k → Set (Fin 1 → M)) (Sat : Set (Fin 2 → M)) : Prop :=
  ∀ f s : M, ![f] ∈ henv.get ⟨0, rLt rfl⟩ →
    (![f, s] ∈ Sat ↔ RelTarskiMClause henv k U Sat f s)

private def RelTarskiD {M : Type} (henv : RelEnv M rHdr) (k : ℕ) (kd : M)
    (U : Fin k → Set (Fin 1 → M)) (Sat : Set (Fin 2 → M)) : Prop :=
  let Om := henv.get ⟨0, rLt rfl⟩
  let Zr := henv.get ⟨1, rLt rfl⟩
  let Sc := henv.get ⟨2, rLt rfl⟩
  let NP := henv.get ⟨3, rLt rfl⟩
  let Dr := henv.get ⟨4, rLt rfl⟩
  let DPi := henv.get ⟨10, rLt rfl⟩
  let DIdx := henv.get ⟨11, rLt rfl⟩
  ∀ f s : M, ![f] ∈ Om ∧ ![kd, s] ∈ Dr →
    (![f, s] ∈ Sat ↔
      (∃ t0 x y p a : M, IsNatAt Zr Sc 0 t0 ∧ ![x] ∈ Om ∧ ![y] ∈ Om ∧
        ![x, y, p] ∈ NP ∧ ![t0, p, f] ∈ NP ∧ ![kd, s, x, a] ∈ DIdx ∧ ![kd, s, y, a] ∈ DIdx) ∨
      (∃ t : Fin k, ∃ t1 tc x p a : M, IsNatAt Zr Sc 1 t1 ∧ IsNatAt Zr Sc t.1 tc ∧
        ![x] ∈ Om ∧ ![tc, x, p] ∈ NP ∧ ![t1, p, f] ∈ NP ∧ ![kd, s, x, a] ∈ DIdx ∧ ![a] ∈ U t) ∨
      (∃ t2 x y z p1 p2 a b c : M, IsNatAt Zr Sc 2 t2 ∧ ![x] ∈ Om ∧ ![y] ∈ Om ∧ ![z] ∈ Om ∧
        ![y, z, p1] ∈ NP ∧ ![x, p1, p2] ∈ NP ∧ ![t2, p2, f] ∈ NP ∧
        ![kd, s, x, a] ∈ DIdx ∧ ![kd, s, y, b] ∈ DIdx ∧ ![kd, s, z, c] ∈ DIdx ∧
        ![kd, a, b, c] ∈ DPi) ∨
      (∃ t3 g : M, IsNatAt Zr Sc 3 t3 ∧ ![g] ∈ Om ∧ ![t3, g, f] ∈ NP ∧ ![g, s] ∉ Sat) ∨
      (∃ t4 g q p : M, IsNatAt Zr Sc 4 t4 ∧ ![g] ∈ Om ∧ ![q] ∈ Om ∧
        ![g, q, p] ∈ NP ∧ ![t4, p, f] ∈ NP ∧ ![g, s] ∈ Sat ∧ ![q, s] ∈ Sat) ∨
      (∃ t5 x g p s' : M, IsNatAt Zr Sc 5 t5 ∧ ![x] ∈ Om ∧ ![g] ∈ Om ∧
        ![x, g, p] ∈ NP ∧ ![t5, p, f] ∈ NP ∧ ![kd, s'] ∈ Dr ∧
        (∀ j a : M, ![j] ∈ Om ∧ j ≠ x ∧ ![kd, s, j, a] ∈ DIdx → ![kd, s', j, a] ∈ DIdx) ∧
        ![g, s'] ∈ Sat))

private def tBlocks : ℕ → List (List ℕ)
  | 0 => [[1, 2]]
  | m + 1 => [1] :: tBlocks m

private theorem tarskiBlocks_len : ∀ m : ℕ, (tBlocks m).length = m + 1
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (tarskiBlocks_len m)

private theorem tarskiBlocks_pos : ∀ (m : ℕ), ∀ bs ∈ tBlocks m, ∀ r ∈ bs, 0 < r
  | 0, _, hbs, r, hr => by
    cases List.mem_singleton.1 hbs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> omega
  | m + 1, bs, hbs, r, hr => by
    rcases List.mem_cons.1 hbs with rfl | hrest
    · cases List.mem_singleton.1 hr; omega
    · exact tarskiBlocks_pos m bs hrest r hr

private def tUP : (m : ℕ) → (ctx : List ℕ) → Fin (m + 1) →
    CtxProj.{0} [1] (bCtx (tBlocks m) ctx)
  | 0, ctx, _ =>
      (CtxProj.head.{0} 1 [2]).comp (CtxProj.ofBHead [1, 2] [] ctx)
  | m + 1, ctx, i =>
      Fin.cases
        (CtxProj.ofBHead.{0} [1] (tBlocks m) ctx)
        (fun j => tUP m (revP [1] ctx) j) i

private def tSatP : (m : ℕ) → (ctx : List ℕ) →
    CtxProj.{0} [2] (bCtx (tBlocks m) ctx)
  | 0, ctx =>
      (CtxProj.head.{0} 2 []).comp
        ((CtxProj.tail.{0} 1 [2]).comp (CtxProj.ofBHead [1, 2] [] ctx))
  | m + 1, ctx => tSatP m (revP [1] ctx)

private def tU {M : Type} :
    (m : ℕ) → BlocksEnv M (tBlocks m) → Fin (m + 1) → Set (Fin 1 → M)
  | 0, ((U, (_, _)), _), _ => U
  | m + 1, ((U, _), rest), i => Fin.cases U (tU m rest) i

private def tSat {M : Type} :
    (m : ℕ) → BlocksEnv M (tBlocks m) → Set (Fin 2 → M)
  | 0, ((_, (Sat, _)), _) => Sat
  | m + 1, (_, rest) => tSat m rest

private theorem tarskiUProj_flatten {M : Type} :
    ∀ (m : ℕ) (ctx : List ℕ) (B : BlocksEnv M (tBlocks m)) (env : RelEnv M ctx)
      (t : Fin (m + 1)),
      ((tUP m ctx t).proj (flatBEnv (tBlocks m) B env)).1 =
        tU m B t
  | 0, _, ((_, (_, ⟨⟩)), ⟨⟩), _, ⟨0, _⟩ => rfl
  | m + 1, ctx, ((U, ⟨⟩), rest), env, t => by
    refine Fin.cases ?_ (fun j => tarskiUProj_flatten m (revP [1] ctx) rest _ j) t
    change ((CtxProj.ofBHead.{0} [1] (tBlocks m) ctx).proj
      (flatBEnv ([1] :: tBlocks m) ((U, (empEnv _)), rest) env)).1 = U
    exact congrArg Prod.fst (ofBlocksHead_flatten [1] (tBlocks m) ctx (U, ⟨⟩) rest env)

private theorem tarskiSatProj_flatten {M : Type} :
    ∀ (m : ℕ) (ctx : List ℕ) (B : BlocksEnv M (tBlocks m)) (env : RelEnv M ctx),
      ((tSatP m ctx).proj (flatBEnv (tBlocks m) B env)).1 =
        tSat m B
  | 0, _, ((_, (_, ⟨⟩)), ⟨⟩), _ => rfl
  | m + 1, ctx, ((_, ⟨⟩), rest), _ =>
    tarskiSatProj_flatten m (revP [1] ctx) rest _

private def relTruthM (n : ℕ) {M : Type} (henv : RelEnv M rHdr) (i : M) : Prop :=
  let Om := henv.get ⟨0, rLt rfl⟩
  let NP := henv.get ⟨3, rLt rfl⟩
  evB true (tBlocks n) fun B =>
    if n % 2 = 0 then
      RelTarskiM henv (n + 1) (tU n B) (tSat n B) ∧
        ∀ kd e s : M, ![kd] ∈ Om ∧ ![e] ∈ Om ∧ ![kd, e, i] ∈ NP →
          ![e, s] ∈ tSat n B
    else
      RelTarskiM henv (n + 1) (tU n B) (tSat n B) →
        ∀ kd e s : M, ![kd] ∈ Om ∧ ![e] ∈ Om ∧ ![kd, e, i] ∈ NP →
          ![e, s] ∈ tSat n B

private def relTruthD (n : ℕ) {M : Type} (henv : RelEnv M rHdr) (i : M) : Prop :=
  let Om := henv.get ⟨0, rLt rfl⟩
  let NP := henv.get ⟨3, rLt rfl⟩
  let Dr := henv.get ⟨4, rLt rfl⟩
  evB true (tBlocks n) fun B =>
    if n % 2 = 0 then
      (∀ kd e : M, ![kd] ∈ Om ∧ ![e] ∈ Om ∧ ![kd, e, i] ∈ NP →
        RelTarskiD henv (n + 1) kd (tU n B) (tSat n B)) ∧
        ∀ kd e s : M, ![kd] ∈ Om ∧ ![e] ∈ Om ∧ ![kd, e, i] ∈ NP ∧ ![kd, s] ∈ Dr →
          ![e, s] ∈ tSat n B
    else
      (∀ kd e : M, ![kd] ∈ Om ∧ ![e] ∈ Om ∧ ![kd, e, i] ∈ NP →
        RelTarskiD henv (n + 1) kd (tU n B) (tSat n B)) →
        ∀ kd e s : M, ![kd] ∈ Om ∧ ![e] ∈ Om ∧ ![kd, e, i] ∈ NP ∧ ![kd, s] ∈ Dr →
          ![e, s] ∈ tSat n B

private theorem relTruthM_paramDef (n : ℕ) :
    IsPBDef rHdr true (n + 1) (relTruthM n) := by
  let full := bCtx (tBlocks n) rHdr
  let pH : CtxProj.{0} rHdr full := CtxProj.ofBBase (tBlocks n) rHdr
  let rOm := fun x => nfo_rel1 pH ⟨0, rLt rfl⟩ rfl x
  let rNP := fun x y z => nfo_rel3 pH ⟨3, rLt rfl⟩ rfl x y z
  let rMP := fun x y z => nfo_rel3 pH ⟨8, rLt rfl⟩ rfl x y z
  let rMI := fun x y z => nfo_rel3 pH ⟨9, rLt rfl⟩ rfl x y z
  let rU := fun (t : Fin (n + 1)) x =>
    nfo_rel1 (tUP n rHdr t) ⟨0, Nat.zero_lt_one⟩ rfl x
  let rSat := fun x y => nfo_rel2 (tSatP n rHdr) ⟨0, Nat.zero_lt_one⟩ rfl x y
  let rNat := fun c (x : ℕ) (hx : x < 30) => nfo_isNatAt pH c x 30 hx
  let rZr := fun x => nfo_rel1 pH ⟨1, rLt rfl⟩ rfl x
  have cl0 : IsNFOForm full (fun E v =>
      ∃ t0 x y p a, ![t0] ∈ (pH.proj E).get ⟨1, rLt rfl⟩ ∧
        ![x] ∈ (pH.proj E).get ⟨0, rLt rfl⟩ ∧
        ![y] ∈ (pH.proj E).get ⟨0, rLt rfl⟩ ∧
        ![x, y, p] ∈ (pH.proj E).get ⟨3, rLt rfl⟩ ∧
        ![t0, p, v 1] ∈ (pH.proj E).get ⟨3, rLt rfl⟩ ∧
        ![v 2, x, a] ∈ (pH.proj E).get ⟨9, rLt rfl⟩ ∧
        ![v 2, y, a] ∈ (pH.proj E).get ⟨9, rLt rfl⟩) :=
    let ⟨f, hf⟩ := nfo_ex0 3 (nfo_ex0 4 (nfo_ex0 5 (nfo_ex0 6 (nfo_ex0 7
      (nfo_and (rZr 3) (nfo_and (rOm 4) (nfo_and (rOm 5) (nfo_and (rNP 4 5 6)
        (nfo_and (rNP 3 6 1) (nfo_and (rMI 2 4 7) (rMI 2 5 7)))))))))))
    ⟨f, fun M E v => (hf M E v).trans (by simp only [Function.update_self, Function.update_of_ne,
      ne_eq, not_false_eq_true, Nat.reduceEqDiff])⟩
  have cl1 := nfo_finOr (n + 1) fun t =>
    let ⟨f, hf⟩ := nfo_ex0 3 (nfo_ex0 4 (nfo_ex0 5 (nfo_ex0 6 (nfo_ex0 7
      (nfo_and (rNat 1 3 (by omega)) (nfo_and (rNat t.1 4 (by omega)) (nfo_and (rOm 5)
        (nfo_and (rNP 4 5 6) (nfo_and (rNP 3 6 1) (nfo_and (rMI 2 5 7) (rU t 7)))))))))))
    (⟨f, fun M E v => (hf M E v).trans (by
      simp only [Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true,
        Nat.reduceEqDiff])⟩ : IsNFOForm full fun E v =>
      ∃ t1 tc x p a,
        IsNatAt ((pH.proj E).get ⟨1, rLt rfl⟩)
          ((pH.proj E).get ⟨2, rLt rfl⟩) 1 t1 ∧
        IsNatAt ((pH.proj E).get ⟨1, rLt rfl⟩)
          ((pH.proj E).get ⟨2, rLt rfl⟩) t.1 tc ∧
        ![x] ∈ (pH.proj E).get ⟨0, rLt rfl⟩ ∧
        ![tc, x, p] ∈ (pH.proj E).get ⟨3, rLt rfl⟩ ∧
        ![t1, p, v 1] ∈ (pH.proj E).get ⟨3, rLt rfl⟩ ∧
        ![v 2, x, a] ∈ (pH.proj E).get ⟨9, rLt rfl⟩ ∧
        ![a] ∈ ((tUP n rHdr t).proj E).get ⟨0, Nat.zero_lt_one⟩)
  have cl2 := nfo_ex0 3 (nfo_ex0 4 (nfo_ex0 5 (nfo_ex0 6 (nfo_ex0 7 (nfo_ex0 8 (nfo_ex0 9
    (nfo_ex0 10
    (nfo_ex0 11 (nfo_and (rNat 2 3 (by omega)) (nfo_and (rOm 4) (nfo_and (rOm 5) (nfo_and (rOm 6)
      (nfo_and (rNP 5 6 7) (nfo_and (rNP 4 7 8) (nfo_and (rNP 3 8 1) (nfo_and (rMI 2 4 9)
        (nfo_and (rMI 2 5 10) (nfo_and (rMI 2 6 11) (rMP 9 10 11)))))))))))))))))))
  have cl3 := nfo_ex0 3 (nfo_ex0 4
    (nfo_and (rNat 3 3 (by omega)) (nfo_and (rOm 4) (nfo_and (rNP 3 4 1) (nfo_not (rSat 4 2))))))
  have cl4 := nfo_ex0 3 (nfo_ex0 4 (nfo_ex0 5 (nfo_ex0 6
    (nfo_and (rNat 4 3 (by omega)) (nfo_and (rOm 4) (nfo_and (rOm 5) (nfo_and (rNP 4 5 6)
      (nfo_and (rNP 3 6 1) (nfo_and (rSat 4 2) (rSat 5 2))))))))))
  have cl5 := nfo_ex0 3 (nfo_ex0 4 (nfo_ex0 5 (nfo_ex0 6 (nfo_ex0 7
    (nfo_and (rNat 5 3 (by omega)) (nfo_and (rOm 4) (nfo_and (rOm 5) (nfo_and (rNP 4 5 6)
      (nfo_and (rNP 3 6 1) (nfo_and
        (nfo_all0 8 (nfo_all0 9 (nfo_imp (nfo_and (rOm 8)
          (nfo_and (nfo_not (nfo_eq 8 4)) (rMI 2 8 9))) (rMI 7 8 9))
         ))
        (rSat 5 7)))))))))))
  have hTar := nfo_all0 1 (nfo_all0 2 (nfo_imp (rOm 1) (nfo_iff (rSat 1 2)
    (nfo_or cl0 (nfo_or cl1 (nfo_or cl2 (nfo_or cl3 (nfo_or cl4 cl5))))))))
  have hGoal := nfo_all0 1 (nfo_all0 2 (nfo_all0 3
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rOm 2) (rNP 1 2 0))) (rSat 2 3))))
  by_cases hpar : n % 2 = 0
  · obtain ⟨φ, hφ⟩ := nfo_and hTar hGoal
    refine ⟨tBlocks n, tarskiBlocks_len n, tarskiBlocks_pos n, φ, fun M henv v => ?_⟩
    simp only [relTruthM, if_pos hpar]
    refine evalBlocks_congr true (tBlocks n) fun B => (hφ M _ v).trans ?_
    have hgu : ∀ t, ((tUP n rHdr t).proj
        (flatBEnv (tBlocks n) B henv)).get ⟨0, Nat.zero_lt_one⟩ =
        tU n B t := tarskiUProj_flatten n rHdr B henv
    have hgs : ((tSatP n rHdr).proj
        (flatBEnv (tBlocks n) B henv)).get ⟨0, Nat.zero_lt_one⟩ =
        tSat n B := tarskiSatProj_flatten n rHdr B henv
    dsimp only [pH]
    simp only [ofBlocksBase_flatten, hgu, hgs, Function.update_self, Function.update_of_ne,
      ne_eq, not_false_eq_true, Nat.reduceEqDiff]
    rfl
  · obtain ⟨φ, hφ⟩ := nfo_imp hTar hGoal
    refine ⟨tBlocks n, tarskiBlocks_len n, tarskiBlocks_pos n, φ, fun M henv v => ?_⟩
    simp only [relTruthM, if_neg hpar]
    refine evalBlocks_congr true (tBlocks n) fun B => (hφ M _ v).trans ?_
    have hgu : ∀ t, ((tUP n rHdr t).proj
        (flatBEnv (tBlocks n) B henv)).get ⟨0, Nat.zero_lt_one⟩ =
        tU n B t := tarskiUProj_flatten n rHdr B henv
    have hgs : ((tSatP n rHdr).proj
        (flatBEnv (tBlocks n) B henv)).get ⟨0, Nat.zero_lt_one⟩ =
        tSat n B := tarskiSatProj_flatten n rHdr B henv
    dsimp only [pH]
    simp only [ofBlocksBase_flatten, hgu, hgs, Function.update_self, Function.update_of_ne,
      ne_eq, not_false_eq_true, Nat.reduceEqDiff]
    rfl

private theorem relTruthD_paramDef (n : ℕ) :
    IsPBDef rHdr true (n + 1) (relTruthD n) := by
  let full := bCtx (tBlocks n) rHdr
  let pH : CtxProj.{0} rHdr full := CtxProj.ofBBase (tBlocks n) rHdr
  let rOm := fun x => nfo_rel1 pH ⟨0, rLt rfl⟩ rfl x
  let rNP := fun x y z => nfo_rel3 pH ⟨3, rLt rfl⟩ rfl x y z
  let rDr := fun x y => nfo_rel2 pH ⟨4, rLt rfl⟩ rfl x y
  let rDP := fun x y z q => nfo_rel4 pH ⟨10, rLt rfl⟩ rfl x y z q
  let rDX := fun x y z q => nfo_rel4 pH ⟨11, rLt rfl⟩ rfl x y z q
  let rU := fun (t : Fin (n + 1)) x =>
    nfo_rel1 (tUP n rHdr t) ⟨0, Nat.zero_lt_one⟩ rfl x
  let rSat := fun x y => nfo_rel2 (tSatP n rHdr) ⟨0, Nat.zero_lt_one⟩ rfl x y
  let rNat := fun c (x : ℕ) (hx : x < 30) => nfo_isNatAt pH c x 30 hx
  let rZr := fun x => nfo_rel1 pH ⟨1, rLt rfl⟩ rfl x
  have cl0 : IsNFOForm full (fun E v =>
      ∃ t0 x y p a, ![t0] ∈ (pH.proj E).get ⟨1, rLt rfl⟩ ∧
        ![x] ∈ (pH.proj E).get ⟨0, rLt rfl⟩ ∧
        ![y] ∈ (pH.proj E).get ⟨0, rLt rfl⟩ ∧
        ![x, y, p] ∈ (pH.proj E).get ⟨3, rLt rfl⟩ ∧
        ![t0, p, v 1] ∈ (pH.proj E).get ⟨3, rLt rfl⟩ ∧
        ![v 20, v 2, x, a] ∈ (pH.proj E).get ⟨11, rLt rfl⟩ ∧
        ![v 20, v 2, y, a] ∈ (pH.proj E).get ⟨11, rLt rfl⟩) :=
    let ⟨f, hf⟩ := nfo_ex0 3 (nfo_ex0 4 (nfo_ex0 5 (nfo_ex0 6 (nfo_ex0 7
      (nfo_and (rZr 3) (nfo_and (rOm 4) (nfo_and (rOm 5) (nfo_and (rNP 4 5 6)
        (nfo_and (rNP 3 6 1) (nfo_and (rDX 20 2 4 7) (rDX 20 2 5 7)))))))))))
    ⟨f, fun M E v => (hf M E v).trans (by simp only [Function.update_self, Function.update_of_ne,
      ne_eq, not_false_eq_true, Nat.reduceEqDiff])⟩
  have cl1 := nfo_finOr (n + 1) fun t =>
    let ⟨f, hf⟩ := nfo_ex0 3 (nfo_ex0 4 (nfo_ex0 5 (nfo_ex0 6 (nfo_ex0 7
      (nfo_and (rNat 1 3 (by omega)) (nfo_and (rNat t.1 4 (by omega)) (nfo_and (rOm 5)
        (nfo_and (rNP 4 5 6) (nfo_and (rNP 3 6 1) (nfo_and (rDX 20 2 5 7) (rU t 7)))))))))))
    (⟨f, fun M E v => (hf M E v).trans (by
      simp only [Function.update_self, Function.update_of_ne, ne_eq, not_false_eq_true,
        Nat.reduceEqDiff])⟩ : IsNFOForm full fun E v =>
      ∃ t1 tc x p a,
        IsNatAt ((pH.proj E).get ⟨1, rLt rfl⟩)
          ((pH.proj E).get ⟨2, rLt rfl⟩) 1 t1 ∧
        IsNatAt ((pH.proj E).get ⟨1, rLt rfl⟩)
          ((pH.proj E).get ⟨2, rLt rfl⟩) t.1 tc ∧
        ![x] ∈ (pH.proj E).get ⟨0, rLt rfl⟩ ∧
        ![tc, x, p] ∈ (pH.proj E).get ⟨3, rLt rfl⟩ ∧
        ![t1, p, v 1] ∈ (pH.proj E).get ⟨3, rLt rfl⟩ ∧
        ![v 20, v 2, x, a] ∈ (pH.proj E).get ⟨11, rLt rfl⟩ ∧
        ![a] ∈ ((tUP n rHdr t).proj E).get ⟨0, Nat.zero_lt_one⟩)
  have cl2 := nfo_ex0 3 (nfo_ex0 4 (nfo_ex0 5 (nfo_ex0 6 (nfo_ex0 7 (nfo_ex0 8 (nfo_ex0 9
    (nfo_ex0 10
    (nfo_ex0 11 (nfo_and (rNat 2 3 (by omega)) (nfo_and (rOm 4) (nfo_and (rOm 5) (nfo_and (rOm 6)
      (nfo_and (rNP 5 6 7) (nfo_and (rNP 4 7 8) (nfo_and (rNP 3 8 1) (nfo_and (rDX 20 2 4 9)
        (nfo_and (rDX 20 2 5 10) (nfo_and (rDX 20 2 6 11) (rDP 20 9 10 11)))))))))))))))))))
  have cl3 := nfo_ex0 3 (nfo_ex0 4
    (nfo_and (rNat 3 3 (by omega)) (nfo_and (rOm 4) (nfo_and (rNP 3 4 1) (nfo_not (rSat 4 2))))))
  have cl4 := nfo_ex0 3 (nfo_ex0 4 (nfo_ex0 5 (nfo_ex0 6
    (nfo_and (rNat 4 3 (by omega)) (nfo_and (rOm 4) (nfo_and (rOm 5) (nfo_and (rNP 4 5 6)
      (nfo_and (rNP 3 6 1) (nfo_and (rSat 4 2) (rSat 5 2))))))))))
  have cl5 := nfo_ex0 3 (nfo_ex0 4 (nfo_ex0 5 (nfo_ex0 6 (nfo_ex0 7
    (nfo_and (rNat 5 3 (by omega)) (nfo_and (rOm 4) (nfo_and (rOm 5) (nfo_and (rNP 4 5 6)
      (nfo_and (rNP 3 6 1) (nfo_and (rDr 20 7) (nfo_and
        (nfo_all0 8 (nfo_all0 9 (nfo_imp (nfo_and (rOm 8)
          (nfo_and (nfo_not (nfo_eq 8 4)) (rDX 20 2 8 9))) (rDX 20 7 8 9))
         ))
        (rSat 5 7))))))))))))
  have hTarBody := nfo_all0 1 (nfo_all0 2 (nfo_imp (nfo_and (rOm 1) (rDr 20 2)) (nfo_iff (rSat 1 2)
    (nfo_or cl0 (nfo_or cl1 (nfo_or cl2 (nfo_or cl3 (nfo_or cl4 cl5))))))))
  have hTar := nfo_all0 20 (nfo_all0 21
    (nfo_imp (nfo_and (rOm 20) (nfo_and (rOm 21) (rNP 20 21 0))) hTarBody))
  have hGoal := nfo_all0 1 (nfo_all0 2 (nfo_all0 3
    (nfo_imp (nfo_and (rOm 1) (nfo_and (rOm 2) (nfo_and (rNP 1 2 0) (rDr 1 3)))) (rSat 2 3))))
  by_cases hpar : n % 2 = 0
  · obtain ⟨φ, hφ⟩ := nfo_and hTar hGoal
    refine ⟨tBlocks n, tarskiBlocks_len n, tarskiBlocks_pos n, φ, fun M henv v => ?_⟩
    simp only [relTruthD, if_pos hpar]
    refine evalBlocks_congr true (tBlocks n) fun B => (hφ M _ v).trans ?_
    have hgu : ∀ t, ((tUP n rHdr t).proj
        (flatBEnv (tBlocks n) B henv)).get ⟨0, Nat.zero_lt_one⟩ =
        tU n B t := tarskiUProj_flatten n rHdr B henv
    have hgs : ((tSatP n rHdr).proj
        (flatBEnv (tBlocks n) B henv)).get ⟨0, Nat.zero_lt_one⟩ =
        tSat n B := tarskiSatProj_flatten n rHdr B henv
    dsimp only [pH]
    simp only [ofBlocksBase_flatten, hgu, hgs, Function.update_self, Function.update_of_ne,
      ne_eq, not_false_eq_true, Nat.reduceEqDiff]
    rfl
  · obtain ⟨φ, hφ⟩ := nfo_imp hTar hGoal
    refine ⟨tBlocks n, tarskiBlocks_len n, tarskiBlocks_pos n, φ, fun M henv v => ?_⟩
    simp only [relTruthD, if_neg hpar]
    refine evalBlocks_congr true (tBlocks n) fun B => (hφ M _ v).trans ?_
    have hgu : ∀ t, ((tUP n rHdr t).proj
        (flatBEnv (tBlocks n) B henv)).get ⟨0, Nat.zero_lt_one⟩ =
        tU n B t := tarskiUProj_flatten n rHdr B henv
    have hgs : ((tSatP n rHdr).proj
        (flatBEnv (tBlocks n) B henv)).get ⟨0, Nat.zero_lt_one⟩ =
        tSat n B := tarskiSatProj_flatten n rHdr B henv
    dsimp only [pH]
    simp only [ofBlocksBase_flatten, hgu, hgs, Function.update_self, Function.update_of_ne,
      ne_eq, not_false_eq_true, Nat.reduceEqDiff]
    rfl

private def ReflCardProp (n : ℕ) (M : Type) : Prop :=
  ∃ (PM : PData M) (κ : ℕ → Cardinal.{0}) (PD : ∀ k, PData (κ k).out),
    (∀ k, Cardinal.aleph0 ≤ κ k) ∧
    StrictMono κ ∧
    (∀ k, κ k ^ Cardinal.aleph0 = κ k) ∧
    Cardinal.mk M = (⨆ k, κ k) ^ Cardinal.aleph0 ∧
    (∀ k, pthSet (n + 1) (PD k) = pthSet (n + 1) PM)

private def transportPD {X Y : Type} (e : X ≃ Y) (P : PData X) : PData Y where
  pi a b := e (P.pi (e.symm a) (e.symm b))
  idx s i := e (P.idx (e.symm s) i)
  pi_inj _ _ _ _ h :=
    let ⟨h1, h2⟩ := P.pi_inj _ _ _ _ (e.injective h)
    ⟨e.symm.injective h1, e.symm.injective h2⟩
  pi_surj z :=
    let ⟨a, b, hab⟩ := P.pi_surj (e.symm z)
    ⟨e a, e b, by rw [e.symm_apply_apply, e.symm_apply_apply, hab, e.apply_symm_apply]⟩
  idx_zero a b := by simp only [e.symm_apply_apply, P.idx_zero, e.apply_symm_apply]
  idx_succ a b i := by simp only [e.symm_apply_apply, P.idx_succ]

private theorem pthSet_transportPD (n : ℕ) {X Y : Type} (e : X ≃ Y) (P : PData X) :
    pthSet n (transportPD e P) = pthSet n P := by
  let Q : PData Y := transportPD e P
  have htar : ∀ (U : Fin n → Set X) (f : ℕ) (s : X),
      tTable n Q (fun t => {y | e.symm y ∈ U t}) f (e s) ↔ tTable n P U f s := by
    intro U f
    induction f using Nat.strongRecOn with
    | ind f ih =>
      intro s
      rw [tarskiTable_isTarski, tarskiTable_isTarski]
      dsimp only [tClause, Q, transportPD]
      simp only [e.symm_apply_apply, e.injective.eq_iff]
      have hc1 : (∃ t : Fin n, ∃ x, f = cPair 1 (cPair t.1 x) ∧
            e (P.idx s x) ∈ {y : Y | e.symm y ∈ U t}) ↔
          (∃ t : Fin n, ∃ x, f = cPair 1 (cPair t.1 x) ∧ P.idx s x ∈ U t) :=
        exists_congr fun t => exists_congr fun x => and_congr_right fun _ => by
          exact ⟨fun (h : e.symm (e (P.idx s x)) ∈ U t) => by rwa [e.symm_apply_apply] at h,
            fun h => show e.symm (e (P.idx s x)) ∈ U t by rwa [e.symm_apply_apply]⟩
      refine or_congr Iff.rfl (or_congr hc1 (or_congr Iff.rfl
        (or_congr (exists_congr fun g => and_congr_right fun hf => not_congr
            (ih g (hf ▸ right_lt_cPair_of_pos (by omega) g) s))
          (or_congr (exists_congr fun g => exists_congr fun q => and_congr_right fun hf =>
              and_congr
                (ih g (hf ▸ lt_of_le_of_lt (by simp only [cPair]; exact Nat.le_add_left g _)
                  (right_lt_cPair_of_pos (by omega) _)) s)
                (ih q (hf ▸ lt_of_le_of_lt (right_le_cPair g q)
                  (right_lt_cPair_of_pos (by omega) _)) s))
            (exists_congr fun x => exists_congr fun g => and_congr_right fun hf => ?_)))))
      have hlt : g < f := hf ▸ lt_of_le_of_lt (right_le_cPair x g)
        (right_lt_cPair_of_pos (by omega) _)
      exact ⟨fun ⟨y', hy', hg⟩ => ⟨e.symm y', hy', (ih g hlt (e.symm y')).1
          (by rwa [e.apply_symm_apply])⟩,
        fun ⟨s', hs', hg⟩ => ⟨e s', fun j hj => by rw [e.symm_apply_apply]; exact hs' j hj,
          (ih g hlt s').2 hg⟩⟩
  have halt : ∀ (k : ℕ) (b : Bool) (A : (Fin k → Set Y) → Prop) (B : (Fin k → Set X) → Prop),
      (∀ U : Fin k → Set X, A (fun t => {y | e.symm y ∈ U t}) ↔ B U) →
        (evalAlt b k A ↔ evalAlt b k B) := by
    intro k; induction k with
    | zero =>
      intro _ A B h
      have h0 : (fun t : Fin 0 => {y : Y | e.symm y ∈ (Fin.elim0 : Fin 0 → Set X) t}) =
          Fin.elim0 := funext fun t => Fin.elim0 t
      simpa only [evalAlt, h0] using h Fin.elim0
    | succ k ih =>
      intro b A B h
      have hcons : ∀ (U₀ : Set X) (rest : Fin k → Set X),
          (@Fin.cons k (fun _ => Set Y) {y : Y | e.symm y ∈ U₀}
              (fun t => {y : Y | e.symm y ∈ rest t})) =
            fun t : Fin (k + 1) => {y : Y | e.symm y ∈ @Fin.cons k (fun _ => Set X) U₀ rest t} :=
        fun _ _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
      cases b
      · refine ⟨fun hA U₀ => (ih true _ _ fun rest => ?_).1 (hA {y | e.symm y ∈ U₀}),
          fun hB V₀ => ?_⟩
        · rw [hcons]; exact h (Fin.cons U₀ rest)
        · let U₀ : Set X := {x | e x ∈ V₀}
          have hUV : ({y : Y | e.symm y ∈ U₀} : Set Y) = V₀ :=
            Set.ext fun y => by change e (e.symm y) ∈ V₀ ↔ y ∈ V₀; rw [e.apply_symm_apply]
          rw [← hUV]
          exact (ih true _ _ fun rest => by rw [hcons]; exact h (Fin.cons U₀ rest)).2 (hB U₀)
      · refine ⟨fun ⟨V₀, hV⟩ => ?_,
          fun ⟨U₀, hU⟩ => ⟨{y | e.symm y ∈ U₀},
            (ih false _ _ fun rest => by rw [hcons]; exact h (Fin.cons U₀ rest)).2 hU⟩⟩
        let U₀ : Set X := {x | e x ∈ V₀}
        have hUV : ({y : Y | e.symm y ∈ U₀} : Set Y) = V₀ :=
          Set.ext fun y => by change e (e.symm y) ∈ V₀ ↔ y ∈ V₀; rw [e.apply_symm_apply]
        rw [← hUV] at hV
        exact ⟨U₀, (ih false _ _ fun rest => by rw [hcons]; exact h (Fin.cons U₀ rest)).1 hV⟩
  ext f
  exact halt n true _ _ fun U =>
    ⟨fun h s => (htar U f s).1 (h (e s)),
      fun h y => by
        have := (htar U f (e.symm y)).2 (h (e.symm y)); rwa [e.apply_symm_apply] at this⟩

private theorem tarskiBlocks_emb_iff {M α : Type} (emb : α → M) (hemb : Function.Injective emb)
    (P : PData α) (e : ℕ) (iota : ℕ → M) (hiota : Function.Injective iota) :
    ∀ (m : ℕ) (b : Bool) (c : ℕ) (pre : Fin c → Set α),
      evB b (tBlocks m) (fun B : BlocksEnv M (tBlocks m) =>
        let Uall : Fin (c + (m + 1)) → Set α := fun t =>
          if h : t.1 < c then pre ⟨t.1, h⟩
          else {x | ![emb x] ∈ tU m B ⟨t.1 - c, Nat.sub_lt_left_of_lt_add (not_lt.1 h) t.2⟩}
        if (if b then m % 2 = 0 else m % 2 = 1) then
          IsTTable (c + (m + 1)) P Uall (fun f x => ![iota f, emb x] ∈ tSat m B) ∧
            ∀ x, ![iota e, emb x] ∈ tSat m B
        else
          IsTTable (c + (m + 1)) P Uall (fun f x => ![iota f, emb x] ∈ tSat m B) →
            ∀ x, ![iota e, emb x] ∈ tSat m B) ↔
      evalAlt b (m + 1) (fun H : Fin (m + 1) → Set α =>
        ∀ x, tTable (c + (m + 1)) P (fun t =>
          if h : t.1 < c then pre ⟨t.1, h⟩
          else H ⟨t.1 - c, Nat.sub_lt_left_of_lt_add (not_lt.1 h) t.2⟩) e x)
  | 0, b, c, pre => by
    let mkU (U₀ : Set α) (t : Fin (c + (0 + 1))) : Set α :=
      if h : t.1 < c then pre ⟨t.1, h⟩ else U₀
    have hmkC (U₀ : Set α) :
        (fun t : Fin (c + (0 + 1)) =>
          if h : t.1 < c then pre ⟨t.1, h⟩
          else (@Fin.cons 0 (fun _ => Set α) U₀ Fin.elim0)
            ⟨t.1 - c, Nat.sub_lt_left_of_lt_add (not_lt.1 h) t.2⟩) = mkU U₀ :=
      funext fun t => by
        by_cases h : t.1 < c
        · simp only [mkU, dif_pos h]
        · simp only [mkU, dif_neg h]
          rw [show (⟨t.1 - c, Nat.sub_lt_left_of_lt_add (not_lt.1 h) t.2⟩ : Fin 1) = 0 from
            Fin.ext (by omega), Fin.cons_zero]
    have hmkE (U : Set (Fin 1 → M)) (Sat : Set (Fin 2 → M)) (u : PUnit) :
        (fun t : Fin (c + (0 + 1)) =>
          if h : t.1 < c then pre ⟨t.1, h⟩
          else {x | ![emb x] ∈ tU 0 ((U, (Sat, u)), PUnit.unit)
            ⟨t.1 - c, Nat.sub_lt_left_of_lt_add (not_lt.1 h) t.2⟩}) =
        mkU {x | ![emb x] ∈ U} :=
      funext fun t => by
        by_cases h : t.1 < c
        · simp only [mkU, dif_pos h]
        · simp only [mkU, dif_neg h]; rfl
    have hwit (U₀ : Set α) : ∃ (U : Set (Fin 1 → M)) (Sat : Set (Fin 2 → M)),
        ({x | ![emb x] ∈ U} : Set α) = U₀ ∧
        IsTTable (c + (0 + 1)) P (mkU U₀) (fun f x => ![iota f, emb x] ∈ Sat) ∧
        ∀ x, ![iota e, emb x] ∈ Sat ↔ tTable (c + (0 + 1)) P (mkU U₀) e x := by
      let U : Set (Fin 1 → M) := {g | ∃ x ∈ U₀, emb x = g 0}
      let Sat : Set (Fin 2 → M) :=
        {g | ∃ f x, g 0 = iota f ∧ g 1 = emb x ∧ tTable (c + (0 + 1)) P (mkU U₀) f x}
      have hU : ({x | ![emb x] ∈ U} : Set α) = U₀ :=
        Set.ext fun x => ⟨fun ⟨y, hy, he⟩ => hemb he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      have hsat (f : ℕ) (x : α) :
          ![iota f, emb x] ∈ Sat ↔ tTable (c + (0 + 1)) P (mkU U₀) f x :=
        ⟨fun ⟨_, _, hf, hx, ht⟩ => hiota hf ▸ hemb hx ▸ ht, fun ht => ⟨f, x, rfl, rfl, ht⟩⟩
      exact ⟨U, Sat, hU, fun f x => (hsat f x).trans
        ((tarskiTable_isTarski _ P (mkU U₀) f x).trans
          (tarskiClause_congr_lt _ P (mkU U₀) (fun g _ y => (hsat g y).symm) x)), hsat e⟩
    cases b <;> simp only [tBlocks, evB, evalAlt, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_mod, Nat.zero_ne_one]
    · refine ⟨fun hall U₀ x => ?_, fun hall ⟨U, ⟨Sat, u⟩⟩ htar x => ?_⟩
      · obtain ⟨U, Sat, hU, hT, hS⟩ := hwit U₀
        rw [hmkC]; exact (hS x).1 (hall (U, (Sat, PUnit.unit))
          (by rw [hmkE, hU]; exact hT) x)
      · rw [hmkE U Sat u] at htar; have hx := hall {y | ![emb y] ∈ U}; rw [hmkC] at hx
        exact (tarskiTable_unique _ P _ htar e x).2 (hx x)
    · refine ⟨fun ⟨⟨U, ⟨Sat, u⟩⟩, htar, hall⟩ => ⟨{x | ![emb x] ∈ U}, fun x => ?_⟩,
        fun ⟨U₀, hall⟩ => ?_⟩
      · rw [hmkC]; rw [hmkE U Sat u] at htar
        exact (tarskiTable_unique _ P _ htar e x).1 (hall x)
      · obtain ⟨U, Sat, hU, hT, hS⟩ := hwit U₀; rw [hmkC] at hall
        exact ⟨(U, (Sat, PUnit.unit)), by rw [hmkE, hU]; exact hT, fun x => (hS x).2 (hall x)⟩
  | m + 1, b, c, pre => by
    have hpar : (if b then (m + 1) % 2 = 0 else (m + 1) % 2 = 1) ↔
        (if !b then m % 2 = 0 else m % 2 = 1) := by
      cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
        omega
    have hlen : c + 1 + (m + 1) = c + (m + 1 + 1) := by omega
    let extP (U₀ : Set α) (j : Fin (c + 1)) : Set α := if h : j.1 < c then pre ⟨j.1, h⟩ else U₀
    have hcast : ∀ {k₁ k₂} (hk : k₁ = k₂) (U₁ : Fin k₁ → Set α) (U₂ : Fin k₂ → Set α),
        (∀ i, U₁ i = U₂ (Fin.cast hk i)) →
        (∀ S, IsTTable k₁ P U₁ S ↔ IsTTable k₂ P U₂ S) ∧
        (∀ f x, tTable k₁ P U₁ f x ↔ tTable k₂ P U₂ f x) := by
      intro _ _ hk _ _ heq; cases hk; cases funext heq; exact ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    have hidx (U₀ : Set α) (F : Fin (m + 1) → Set α) (G : Fin (m + 1 + 1) → Set α)
        (h0 : G 0 = U₀) (hs : ∀ k, G k.succ = F k) (i : Fin (c + 1 + (m + 1))) :
        (if h : i.1 < c + 1 then extP U₀ ⟨i.1, h⟩
         else F ⟨i.1 - (c + 1), Nat.sub_lt_left_of_lt_add (not_lt.1 h) i.2⟩) =
        (if h : i.1 < c then pre ⟨i.1, h⟩
         else G ⟨i.1 - c, Nat.sub_lt_left_of_lt_add (not_lt.1 h) (hlen ▸ i.2)⟩) := by
      by_cases h1 : i.1 < c
      · rw [dif_pos (Nat.lt_succ_of_lt h1), dif_pos h1]; exact dif_pos h1
      · by_cases h2 : i.1 = c
        · rw [dif_pos (by omega), dif_neg h1]; dsimp only [extP]; rw [dif_neg h1]
          rw [show (⟨i.1 - c, _⟩ : Fin (m + 1 + 1)) = 0 from Fin.ext (by dsimp; omega), h0]
        · have hn : ¬ i.1 < c + 1 := by omega
          rw [dif_neg hn, dif_neg h1]
          rw [show (⟨i.1 - c, _⟩ : Fin (m + 1 + 1)) =
            (⟨i.1 - (c + 1), Nat.sub_lt_left_of_lt_add (not_lt.1 hn) i.2⟩ : Fin (m + 1)).succ
            from Fin.ext (by change i.1 - c = i.1 - (c + 1) + 1; omega), hs]
    have hstep (U : Set (Fin 1 → M)) :
        evB (!b) (tBlocks m) (fun rest =>
          let B : BlocksEnv M (tBlocks (m + 1)) := ((U, ⟨⟩), rest)
          let Uall : Fin (c + (m + 1 + 1)) → Set α := fun t =>
            if h : t.1 < c then pre ⟨t.1, h⟩
            else {x | ![emb x] ∈ tU (m + 1) B ⟨t.1 - c, Nat.sub_lt_left_of_lt_add (not_lt.1 h) t.2⟩}
          if (if b then (m + 1) % 2 = 0 else (m + 1) % 2 = 1) then
            IsTTable (c + (m + 1 + 1)) P Uall (fun f x => ![iota f, emb x] ∈ tSat (m + 1) B) ∧
              ∀ x, ![iota e, emb x] ∈ tSat (m + 1) B
          else
            IsTTable (c + (m + 1 + 1)) P Uall (fun f x => ![iota f, emb x] ∈ tSat (m + 1) B) →
              ∀ x, ![iota e, emb x] ∈ tSat (m + 1) B) ↔
        evalAlt (!b) (m + 1) (fun H : Fin (m + 1) → Set α =>
          ∀ x, tTable (c + (m + 1 + 1)) P (fun t =>
            if h : t.1 < c then pre ⟨t.1, h⟩
            else (@Fin.cons (m + 1) (fun _ => Set α) {x | ![emb x] ∈ U} H)
              ⟨t.1 - c, Nat.sub_lt_left_of_lt_add (not_lt.1 h) t.2⟩) e x) := by
      refine (evalBlocks_congr (!b) (tBlocks m) fun rest => ?_).trans
        ((tarskiBlocks_emb_iff emb hemb P e iota hiota m (!b) (c + 1)
          (extP {x | ![emb x] ∈ U})).trans (evalAlt_congr (!b) (m + 1) fun H =>
            forall_congr' fun x => (hcast hlen _ (fun t : Fin (c + (m + 1 + 1)) =>
              if h : t.1 < c then pre ⟨t.1, h⟩
              else (@Fin.cons (m + 1) (fun _ => Set α) {x | ![emb x] ∈ U} H)
                ⟨t.1 - c, Nat.sub_lt_left_of_lt_add (not_lt.1 h) t.2⟩)
              (hidx {x | ![emb x] ∈ U} H _ rfl fun _ => rfl)).2 e x))
      have hT := (hcast hlen _ (fun t : Fin (c + (m + 1 + 1)) =>
        if h : t.1 < c then pre ⟨t.1, h⟩
        else {x | ![emb x] ∈ tU (m + 1) ((U, PUnit.unit), rest)
          ⟨t.1 - c, Nat.sub_lt_left_of_lt_add (not_lt.1 h) t.2⟩})
        (hidx {x | ![emb x] ∈ U} (fun k => {x | ![emb x] ∈ tU m rest k})
          (fun k => {x | ![emb x] ∈ tU (m + 1) ((U, PUnit.unit), rest) k}) rfl fun _ => rfl)).1
        (fun f x => ![iota f, emb x] ∈ tSat m rest)
      by_cases hp : (if !b then m % 2 = 0 else m % 2 = 1)
      · rw [if_pos (hpar.2 hp), if_pos hp]; exact and_congr_left fun _ => hT.symm
      · rw [if_neg (mt hpar.1 hp), if_neg hp]; exact imp_congr_left hT.symm
    have hsurj (U₀ : Set α) : ∃ U : Set (Fin 1 → M), ({x | ![emb x] ∈ U} : Set α) = U₀ :=
      ⟨{g | ∃ x ∈ U₀, emb x = g 0},
        Set.ext fun x => ⟨fun ⟨y, hy, he⟩ => hemb he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩⟩
    cases b <;> simp only [tBlocks, evB, evalAlt]
    · exact ⟨fun h U₀ => let ⟨U, hU⟩ := hsurj U₀; hU ▸ (hstep U).1 (h (U, ⟨⟩)),
        fun h ⟨U, _⟩ => (hstep U).2 (h _)⟩
    · exact ⟨fun ⟨⟨U, _⟩, h⟩ => ⟨_, (hstep U).1 h⟩,
        fun ⟨U₀, h⟩ => let ⟨U, hU⟩ := hsurj U₀; ⟨(U, ⟨⟩), (hstep U).2 (hU ▸ h)⟩⟩

private theorem card_typein_lt_ord {X : Type} (r : X → X → Prop) [IsWellOrder X r]
    (hr : Ordinal.type r = (Cardinal.mk X).ord) {c : Cardinal.{0}} (hc : c ≤ Cardinal.mk X) :
    Cardinal.mk {x : X | Ordinal.typein r x < c.ord} = c := by
  have hle : c.ord ≤ Ordinal.type r := hr ▸ Cardinal.ord_le_ord.2 hc
  let S : Set X := {x : X | Ordinal.typein r x < c.ord}
  let sr : S → S → Prop := fun a b => r a.1 b.1
  have _ : IsWellOrder S sr :=
    RelEmbedding.isWellOrder ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  let f : @InitialSeg S X sr r :=
    ⟨⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩, fun a b hba =>
      ⟨⟨b, lt_trans ((Ordinal.typein_lt_typein r).2 hba) a.2⟩, rfl⟩⟩
  have hti : ∀ x : S, Ordinal.typein sr x = Ordinal.typein r x.1 := fun x =>
    Ordinal.type_eq.2 ⟨{
      toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun z => ⟨⟨z.1, lt_trans ((Ordinal.typein_lt_typein r).2 z.2) x.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }⟩
  let _ := f
  have htype : Ordinal.type sr = c.ord := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      obtain ⟨x, hx⟩ := Ordinal.typein_surj sr (lt_of_not_ge hgt)
      exact lt_irrefl c.ord (by have h2 := x.2; change Ordinal.typein r x.1 < c.ord at h2
                                rwa [← hti x, hx] at h2)
    · by_contra hlt
      obtain ⟨x, hx⟩ := Ordinal.typein_surj r (lt_of_lt_of_le (lt_of_not_ge hlt) hle)
      have hxS : x ∈ S := by
        change Ordinal.typein r x < c.ord; rw [hx]; exact lt_of_not_ge hlt
      have htx : Ordinal.typein sr ⟨x, hxS⟩ < Ordinal.type sr := Ordinal.typein_lt_type sr ⟨x, hxS⟩
      rw [hti ⟨x, hxS⟩, hx] at htx
      exact lt_irrefl _ htx
  have hcard := congrArg Ordinal.card htype
  rwa [Ordinal.card_type, Cardinal.card_ord] at hcard

private theorem rSpec_decode (n : ℕ) {M : Type} (henv : RelEnv M rHdr)
    (hspec : RSpec henv) :
    ∃ (iota : ℕ → M) (PM : PData M) (D : ℕ → Set M) (PD0 : ∀ k, PData (D k)),
      (∀ a, ![a] ∈ henv.get ⟨0, rLt rfl⟩ ↔ ∃ k, iota k = a) ∧
      ![iota 0] ∈ henv.get ⟨1, rLt rfl⟩ ∧
      (∀ k, ![iota k, iota (k + 1)] ∈ henv.get ⟨2, rLt rfl⟩) ∧
      (∀ k x, x ∈ D k ↔ ![iota k, x] ∈ henv.get ⟨4, rLt rfl⟩) ∧
      (∀ a b, ![a, b, PM.pi a b] ∈ henv.get ⟨8, rLt rfl⟩) ∧
      (∀ s j, ![s, iota j, PM.idx s j] ∈ henv.get ⟨9, rLt rfl⟩) ∧
      (∀ k (a b : D k),
        ![iota k, a.1, b.1, ((PD0 k).pi a b).1] ∈ henv.get ⟨10, rLt rfl⟩) ∧
      (∀ k (s : D k) j,
        ![iota k, s.1, iota j, ((PD0 k).idx s j).1] ∈ henv.get ⟨11, rLt rfl⟩) ∧
      (∀ k, Cardinal.aleph0 ≤ Cardinal.mk (D k)) ∧
      StrictMono (fun k => Cardinal.mk (D k)) ∧
      (∀ k, (Cardinal.mk (D k)) ^ Cardinal.aleph0 = Cardinal.mk (D k)) ∧
      Cardinal.mk M = (⨆ k, Cardinal.mk (D k)) ^ Cardinal.aleph0 ∧
      (∀ k e, relTruthM n henv (iota (cPair k e)) ↔ e ∈ pthSet (n + 1) PM) ∧
      (∀ k e, relTruthD n henv (iota (cPair k e)) ↔ e ∈ pthSet (n + 1) (PD0 k)) := by
    let Om := henv.get ⟨0, rLt rfl⟩
    let Zr := henv.get ⟨1, rLt rfl⟩
    let Sc := henv.get ⟨2, rLt rfl⟩
    let NP := henv.get ⟨3, rLt rfl⟩
    let Dr := henv.get ⟨4, rLt rfl⟩
    let DInf := henv.get ⟨5, rLt rfl⟩
    let Gam := henv.get ⟨6, rLt rfl⟩
    let GamD := henv.get ⟨7, rLt rfl⟩
    let MPi := henv.get ⟨8, rLt rfl⟩
    let MIdx := henv.get ⟨9, rLt rfl⟩
    let DPi := henv.get ⟨10, rLt rfl⟩
    let DIdx := henv.get ⟨11, rLt rfl⟩
    rcases hspec with ⟨⟨z₀, hz₀, hzOm, hzU⟩, hsTot, hsNoZ, hsInj, hInd,
      hNPTot, hNP00, hNP0S, hNPS,
      hDSub, hDITot, hDIInj, hDINo, hDLt,
      hGmTot, hGmInj, hGmSurj,
      hGDTot, hGDInj, hGDSurj,
      hMPTot, hMPInj, hMPSurj, hMITot, hMI0, hMIS,
      hDPTot, hDPInj, hDPSurj, hDXTot, hDX0, hDXS⟩
    classical
    let sFun : M → M := fun a => if ha : ![a] ∈ Om then (hsTot a ha).choose else a
    let iota : ℕ → M := fun k => (sFun^[k]) z₀
    have hiotaOm : ∀ k, ![iota k] ∈ Om := fun k => by
      induction k with
      | zero => exact hzOm
      | succ k ih =>
        simp only [iota, Function.iterate_succ', Function.comp_apply, sFun, dif_pos ih]
        exact (hsTot _ ih).choose_spec.1
    have hiotaSc : ∀ k, ![iota k, iota (k + 1)] ∈ Sc := fun k => by
      simp only [iota, Function.iterate_succ', Function.comp_apply, sFun, dif_pos (hiotaOm k)]
      exact (hsTot _ (hiotaOm k)).choose_spec.2.1
    have hScEq : ∀ k b, ![iota k, b] ∈ Sc → b = iota (k + 1) := fun k b hb =>
      ((hsTot _ (hiotaOm k)).choose_spec.2.2 b hb).trans
        (by simp only [iota, Function.iterate_succ', Function.comp_apply, sFun,
          dif_pos (hiotaOm k)])
    have hiotaInj : Function.Injective iota := by
      intro a b; induction a generalizing b with
      | zero =>
        cases b with
        | zero => exact fun _ => rfl
        | succ b =>
          exact fun h => False.elim (hsNoZ (iota b) z₀ ⟨hiotaOm b, hz₀⟩
            (by change z₀ = iota (b + 1) at h; rw [h]; exact hiotaSc b))
      | succ a ih =>
        cases b with
        | zero =>
          exact fun h => False.elim (hsNoZ (iota a) z₀ ⟨hiotaOm a, hz₀⟩
            (by change iota (a + 1) = z₀ at h; rw [← h]; exact hiotaSc a))
        | succ b =>
          exact fun h => congrArg Nat.succ (ih (hsInj _ _ (iota (a + 1))
            ⟨hiotaOm a, hiotaOm b, hiotaSc a, by rw [h]; exact hiotaSc b⟩))
    have hOmIff : ∀ a, ![a] ∈ Om ↔ ∃ k, iota k = a := fun a =>
      ⟨fun ha => hInd {g | ∃ k, iota k = g 0}
        ⟨fun b hb => ⟨0, (hzU b hb).symm⟩, fun b c ⟨_, ⟨k, hk⟩, hbc⟩ => by
          have : b = iota k := hk.symm; subst this
          exact ⟨k + 1, (hScEq k c hbc).symm⟩⟩ a ha,
        fun ⟨k, hk⟩ => hk ▸ hiotaOm k⟩
    have hNatIff : ∀ c a, IsNatAt Zr Sc c a ↔ a = iota c := by
      intro c; induction c with
      | zero => intro a; exact ⟨fun h => hzU a h, fun h => h ▸ hz₀⟩
      | succ c ih =>
        intro a; refine ⟨fun ⟨b, hb, hba⟩ => ?_, fun h => h ▸ ⟨iota c, (ih _).2 rfl, hiotaSc c⟩⟩
        rw [(ih b).1 hb] at hba; exact hScEq c a hba
    have hNPmem : ∀ a b, ![iota a, iota b, iota (cPair a b)] ∈ NP := by
      have bySum : ∀ s a b, a + b = s → ![iota a, iota b, iota (cPair a b)] ∈ NP := by
        intro s; induction s with
        | zero =>
          intro a b hs
          have ha : a = 0 := by omega
          have hb : b = 0 := by omega
          subst ha; subst hb; exact hNP00 z₀ hz₀
        | succ s ihs =>
          intro a; induction a with
          | zero =>
            intro b hs
            have hb : b = s + 1 := by omega
            subst hb; rw [cPair_zero_succ]
            exact hNP0S z₀ (iota s) (iota (s + 1)) (iota (cPair s 0)) (iota (cPair s 0 + 1))
              ⟨hz₀, hiotaOm s, hiotaSc s, ihs s 0 (by omega), hiotaSc _⟩
          | succ a iha =>
            intro b hs; rw [cPair_succ_left]
            exact hNPS (iota a) (iota (a + 1)) (iota b) (iota (b + 1))
              (iota (cPair a (b + 1))) (iota (cPair a (b + 1) + 1))
              ⟨hiotaOm a, hiotaOm b, hiotaSc a, hiotaSc b, iha (b + 1) (by omega), hiotaSc _⟩
      exact fun a b => bySum (a + b) a b rfl
    have hNPIff : ∀ a b c, ![iota a, iota b, c] ∈ NP ↔ c = iota (cPair a b) := fun a b c =>
      ⟨fun h => ((hNPTot _ _ ⟨hiotaOm a, hiotaOm b⟩).choose_spec.2.2 c h).trans
          ((hNPTot _ _ ⟨hiotaOm a, hiotaOm b⟩).choose_spec.2.2 _ (hNPmem a b)).symm,
        fun h => h ▸ hNPmem a b⟩
    let D (k : ℕ) : Set M := {x | ![iota k, x] ∈ Dr}
    have hDmono : ∀ {k₁ k₂}, k₁ ≤ k₂ → D k₁ ⊆ D k₂ := by
      intro k₁ k₂ h; induction h with
      | refl => exact fun _ hx => hx
      | @step m _ ih => exact fun x hx => hDSub _ _ x ⟨hiotaOm m, hiotaSc m, ih hx⟩
    have hDinf : ∀ k, Infinite (D k) := fun k => by
      obtain ⟨y₀, hy₀, hmiss⟩ := hDINo (iota k) (hiotaOm k)
      let f : D k → D k := fun x =>
        ⟨(hDITot (iota k) x.1 ⟨hiotaOm k, x.2⟩).choose,
          (hDITot (iota k) x.1 ⟨hiotaOm k, x.2⟩).choose_spec.1⟩
      have hfm : ∀ x : D k, ![iota k, x.1, (f x).1] ∈ DInf := fun x =>
        (hDITot (iota k) x.1 ⟨hiotaOm k, x.2⟩).choose_spec.2.1
      have hfinj : Function.Injective f := fun x₁ x₂ h =>
        Subtype.ext (hDIInj (iota k) x₁.1 x₂.1 (f x₁).1
          ⟨hiotaOm k, x₁.2, x₂.2, hfm x₁, congrArg Subtype.val h ▸ hfm x₂⟩)
      have hiter : Function.Injective (fun m : ℕ => (f^[m]) ⟨y₀, hy₀⟩) := by
        intro a b; induction a generalizing b with
        | zero =>
          cases b with
          | zero => exact fun _ => rfl
          | succ b =>
            simp only [Function.iterate_zero, id_eq, Function.iterate_succ', Function.comp_apply]
            exact fun h => False.elim (hmiss _ ((f^[b]) ⟨y₀, hy₀⟩).2
              (by have hv : y₀ = (f ((f^[b]) ⟨y₀, hy₀⟩)).1 := congrArg Subtype.val h
                  have hm := hfm ((f^[b]) ⟨y₀, hy₀⟩); rwa [← hv] at hm))
        | succ a ih =>
          cases b with
          | zero =>
            simp only [Function.iterate_zero, id_eq, Function.iterate_succ', Function.comp_apply]
            exact fun h => False.elim (hmiss _ ((f^[a]) ⟨y₀, hy₀⟩).2
              (by have hv : (f ((f^[a]) ⟨y₀, hy₀⟩)).1 = y₀ := congrArg Subtype.val h
                  have hm := hfm ((f^[a]) ⟨y₀, hy₀⟩); rwa [hv] at hm))
          | succ b =>
            simp only [Function.iterate_succ', Function.comp_apply]
            exact fun h => congrArg Nat.succ (ih (hfinj h))
      exact Infinite.of_injective _ hiter
    let κ : ℕ → Cardinal.{0} := fun k => Cardinal.mk (D k)
    have hκinf : ∀ k, Cardinal.aleph0 ≤ κ k := fun k =>
      have _ := hDinf k; Cardinal.infinite_iff.1 inferInstance
    have hκstep : ∀ k, κ k < κ (k + 1) := fun k => by
      have hle : κ k ≤ κ (k + 1) := Cardinal.mk_le_mk_of_subset (hDmono (Nat.le_succ k))
      refine lt_of_le_of_ne hle fun heq => ?_
      obtain ⟨e⟩ := Cardinal.eq.1 heq
      let Hr : Set (Fin 2 → M) := {g | ∃ hx : g 0 ∈ D k, (e ⟨g 0, hx⟩).1 = g 1}
      obtain ⟨y, hy, hno⟩ := hDLt Hr (iota k) (iota (k + 1)) ⟨hiotaOm k, hiotaSc k⟩
        fun x hx => ⟨(e ⟨x, hx⟩).1, ⟨hx, rfl⟩, fun z ⟨_, hz⟩ => hz.symm⟩
      let x := e.symm ⟨y, hy⟩
      exact hno x.1 x.2 ⟨x.2, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
    have hκmono : StrictMono κ := strictMono_nat_of_lt_succ hκstep
    let DU : Set M := {y | ∃ a, ![a] ∈ Om ∧ ![a, y] ∈ Dr}
    have hDUIff : ∀ y, y ∈ DU ↔ y ∈ ⋃ k, D k := fun y =>
      ⟨fun ⟨a, ha, hay⟩ => let ⟨k, hk⟩ := (hOmIff a).1 ha;
        Set.mem_iUnion.2 ⟨k, by change ![iota k, y] ∈ Dr; rwa [hk]⟩,
        fun h => let ⟨k, hk⟩ := Set.mem_iUnion.1 h; ⟨iota k, hiotaOm k, hk⟩⟩
    have hDUcard : Cardinal.mk DU ≤ ⨆ k, κ k := by
      have hsurj : Function.Surjective
          (fun p : Σ k : ℕ, D k => (⟨p.2.1, iota p.1, hiotaOm p.1, p.2.2⟩ : DU)) :=
        fun ⟨x, hx⟩ => let ⟨k, hxk⟩ := Set.mem_iUnion.1 ((hDUIff x).1 hx); ⟨⟨k, ⟨x, hxk⟩⟩, rfl⟩
      have hsum : Cardinal.sum κ ≤ Cardinal.aleph0 * (⨆ k, κ k) := by
        have hs := Cardinal.sum_le_sum κ (fun _ : ℕ => ⨆ k, κ k)
          (le_ciSup Cardinal.bddAbove_of_small)
        rwa [Cardinal.sum_const', Cardinal.mk_nat] at hs
      have hlamInf : Cardinal.aleph0 ≤ ⨆ k, κ k :=
        le_trans (hκinf 0) (le_ciSup Cardinal.bddAbove_of_small 0)
      calc Cardinal.mk DU ≤ Cardinal.mk (Σ k : ℕ, D k) := Cardinal.mk_le_of_surjective hsurj
        _ = Cardinal.sum κ := Cardinal.mk_sigma _
        _ ≤ Cardinal.aleph0 * (⨆ k, κ k) := hsum
        _ = ⨆ k, κ k := by
          rw [mul_comm, Cardinal.mul_eq_max hlamInf le_rfl, max_eq_left hlamInf]
    let gmFun (x : M) (j : ℕ) : DU :=
      ⟨(hGmTot x (iota j) (hiotaOm j)).choose, (hGmTot x (iota j) (hiotaOm j)).choose_spec.1⟩
    have hgmEq : ∀ x j y, ![x, iota j, y] ∈ Gam ↔ y = (gmFun x j).1 := fun x j y =>
      ⟨fun h => (hGmTot x (iota j) (hiotaOm j)).choose_spec.2.2 y h,
        fun h => h ▸ (hGmTot x (iota j) (hiotaOm j)).choose_spec.2.1⟩
    have hgmBij : Function.Bijective gmFun :=
      ⟨fun x₁ x₂ h => hGmInj x₁ x₂ fun j y hj => by
          obtain ⟨k, rfl⟩ := (hOmIff j).1 hj
          exact ⟨fun h1 => (hgmEq x₂ k y).2 (((hgmEq x₁ k y).1 h1).trans (congrArg Subtype.val
            (congrFun h k))),
              fun h2 => (hgmEq x₁ k y).2 (((hgmEq x₂ k y).1 h2).trans (congrArg Subtype.val
                (congrFun h k)).symm)⟩,
        fun f => by
          let Gr : Set (Fin 2 → M) := {g | ∃ k, g 0 = iota k ∧ g 1 = (f k).1}
          obtain ⟨x, hx⟩ := hGmSurj Gr fun j hj => by
            obtain ⟨k, rfl⟩ := (hOmIff j).1 hj
            refine ⟨(f k).1, (f k).2, ⟨k, rfl, rfl⟩, fun z ⟨k', hk', hz⟩ => ?_⟩
            cases hiotaInj hk'; exact hz
          refine ⟨x, funext fun k => Subtype.ext ?_⟩
          exact ((hgmEq x k (f k).1).1 ((hx (iota k) (f k).1 (hiotaOm k)).2 ⟨k, rfl, rfl⟩)).symm⟩
    have hDUeq : Cardinal.mk DU = ⨆ k, κ k :=
      le_antisymm hDUcard (ciSup_le fun k =>
        Cardinal.mk_le_mk_of_subset (show D k ⊆ DU from fun _ hx => ⟨iota k, hiotaOm k, hx⟩))
    have hcardM : Cardinal.mk M = (⨆ k, κ k) ^ Cardinal.aleph0 := by
      have h1 : Cardinal.mk M = Cardinal.mk (ℕ → DU) :=
        Cardinal.mk_congr (Equiv.ofBijective _ hgmBij)
      simp only [h1, Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id, hDUeq]
    have hκpow : ∀ k, κ k ^ Cardinal.aleph0 = κ k := fun k => by
      let gdFun : D k → (ℕ → D k) := fun x j =>
        ⟨(hGDTot (iota k) x.1 (iota j) ⟨hiotaOm k, x.2, hiotaOm j⟩).choose,
          (hGDTot (iota k) x.1 (iota j) ⟨hiotaOm k, x.2, hiotaOm j⟩).choose_spec.1⟩
      have hgdEq : ∀ (x : D k) j y, ![iota k, x.1, iota j, y] ∈ GamD ↔ y = (gdFun x j).1 :=
        fun x j y =>
          ⟨fun h => (hGDTot (iota k) x.1 (iota j) ⟨hiotaOm k, x.2, hiotaOm j⟩).choose_spec.2.2 y h,
            fun h => h ▸ (hGDTot (iota k) x.1 (iota j) ⟨hiotaOm k, x.2, hiotaOm j⟩).choose_spec.2.1⟩
      have hgdBij : Function.Bijective gdFun :=
        ⟨fun x₁ x₂ h => Subtype.ext (hGDInj (iota k) x₁.1 x₂.1 ⟨hiotaOm k, x₁.2, x₂.2⟩
            fun j y hj => by
              obtain ⟨m, rfl⟩ := (hOmIff j).1 hj
              exact ⟨fun h1 => (hgdEq x₂ m y).2 (((hgdEq x₁ m y).1 h1).trans (congrArg Subtype.val
                (congrFun h m))),
                fun h2 => (hgdEq x₁ m y).2 (((hgdEq x₂ m y).1 h2).trans (congrArg Subtype.val
                  (congrFun h m)).symm)⟩),
          fun f => by
            let GDr : Set (Fin 2 → M) := {g | ∃ m, g 0 = iota m ∧ g 1 = (f m).1}
            obtain ⟨x, hxD, hx⟩ := hGDSurj GDr (iota k) (hiotaOm k) fun j hj => by
              obtain ⟨m, rfl⟩ := (hOmIff j).1 hj
              refine ⟨(f m).1, (f m).2, ⟨m, rfl, rfl⟩, fun z ⟨m', hm', hz⟩ => ?_⟩
              cases hiotaInj hm'; exact hz
            refine ⟨⟨x, hxD⟩, funext fun m => Subtype.ext ?_⟩
            exact ((hgdEq ⟨x, hxD⟩ m (f m).1).1
              ((hx (iota m) (f m).1 (hiotaOm m)).2 ⟨m, rfl, rfl⟩)).symm⟩
      have h1 : κ k = Cardinal.mk (ℕ → D k) := Cardinal.mk_congr (Equiv.ofBijective _ hgdBij)
      simp only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id] at h1
      exact h1.symm
    let PM : PData M :=
      { pi := fun a b => (hMPTot a b).choose
        idx := fun s j => (hMITot s (iota j) (hiotaOm j)).choose
        pi_inj := fun a₁ b₁ a₂ b₂ h =>
          hMPInj a₁ b₁ a₂ b₂ _ ⟨(hMPTot a₁ b₁).choose_spec.1, h ▸ (hMPTot a₂ b₂).choose_spec.1⟩
        pi_surj := fun c =>
          let ⟨a, b, hab⟩ := hMPSurj c
          ⟨a, b, ((hMPTot a b).choose_spec.2 c hab).symm⟩
        idx_zero := fun a b =>
          ((hMITot _ (iota 0) (hiotaOm 0)).choose_spec.2 a
            (hMI0 a b _ z₀ ⟨(hMPTot a b).choose_spec.1, hz₀⟩)).symm
        idx_succ := fun a b j =>
          ((hMITot _ (iota (j + 1)) (hiotaOm (j + 1))).choose_spec.2 _
            (hMIS a b _ (iota j) (iota (j + 1)) _
              ⟨(hMPTot a b).choose_spec.1, hiotaOm j, hiotaSc j,
                (hMITot b (iota j) (hiotaOm j)).choose_spec.1⟩)).symm }
    have hMPiff : ∀ a b c, ![a, b, c] ∈ MPi ↔ PM.pi a b = c := fun a b c =>
      ⟨fun h => ((hMPTot a b).choose_spec.2 c h).symm,
        fun h => h ▸ (hMPTot a b).choose_spec.1⟩
    have hMIiff : ∀ s j a, ![s, iota j, a] ∈ MIdx ↔ PM.idx s j = a := fun s j a =>
      ⟨fun h => ((hMITot s (iota j) (hiotaOm j)).choose_spec.2 a h).symm,
        fun h => h ▸ (hMITot s (iota j) (hiotaOm j)).choose_spec.1⟩
    let PD0 (k : ℕ) : PData (D k) :=
      { pi := fun a b =>
          ⟨(hDPTot (iota k) a.1 b.1 ⟨hiotaOm k, a.2, b.2⟩).choose,
            (hDPTot (iota k) a.1 b.1 ⟨hiotaOm k, a.2, b.2⟩).choose_spec.1⟩
        idx := fun s j =>
          ⟨(hDXTot (iota k) s.1 (iota j) ⟨hiotaOm k, s.2, hiotaOm j⟩).choose,
            (hDXTot (iota k) s.1 (iota j) ⟨hiotaOm k, s.2, hiotaOm j⟩).choose_spec.1⟩
        pi_inj := fun a₁ b₁ a₂ b₂ h => by
          obtain ⟨h1, h2⟩ := hDPInj (iota k) a₁.1 b₁.1 a₂.1 b₂.1 _
            ⟨hiotaOm k, a₁.2, b₁.2, a₂.2, b₂.2,
              (hDPTot (iota k) a₁.1 b₁.1 ⟨hiotaOm k, a₁.2, b₁.2⟩).choose_spec.2.1,
              by have h2p := (hDPTot (iota k) a₂.1 b₂.1 ⟨hiotaOm k, a₂.2, b₂.2⟩).choose_spec.2.1
                 exact (congrArg (fun z => ![iota k, a₂.1, b₂.1,
                   z] ∈ DPi) (congrArg Subtype.val h).symm).mp h2p⟩
          exact ⟨Subtype.ext h1, Subtype.ext h2⟩
        pi_surj := fun c => by
          obtain ⟨a, b, ha, hb, hab⟩ := hDPSurj (iota k) c.1 ⟨hiotaOm k, c.2⟩
          exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext
            ((hDPTot (iota k) a b ⟨hiotaOm k, ha, hb⟩).choose_spec.2.2 c.1 hab).symm⟩
        idx_zero := fun a b => by
          let hp := hDPTot (iota k) a.1 b.1 ⟨hiotaOm k, a.2, b.2⟩
          exact Subtype.ext ((hDXTot (iota k) hp.choose (iota 0)
            ⟨hiotaOm k, hp.choose_spec.1, hiotaOm 0⟩).choose_spec.2.2 a.1
            (hDX0 (iota k) a.1 b.1 hp.choose z₀
              ⟨hiotaOm k, a.2, b.2, hp.choose_spec.2.1, hz₀⟩)).symm
        idx_succ := fun a b j => by
          let hp := hDPTot (iota k) a.1 b.1 ⟨hiotaOm k, a.2, b.2⟩
          let hd := hDXTot (iota k) b.1 (iota j) ⟨hiotaOm k, b.2, hiotaOm j⟩
          exact Subtype.ext ((hDXTot (iota k) hp.choose (iota (j + 1))
            ⟨hiotaOm k, hp.choose_spec.1, hiotaOm (j + 1)⟩).choose_spec.2.2 hd.choose
            (hDXS (iota k) a.1 b.1 hp.choose (iota j) (iota (j + 1)) hd.choose
              ⟨hiotaOm k, a.2, b.2, hp.choose_spec.2.1,
                hiotaOm j, hiotaSc j, hd.choose_spec.2.1⟩)).symm }
    have hTarStep {α : Type} (P : PData α) (emb : α → M) (hemb : Function.Injective emb)
        (Dom : M → Prop) (hDom : ∀ y, Dom y ↔ ∃ a, emb a = y)
        (PiR : M → M → M → Prop) (hPi : ∀ a b c, PiR (emb a) (emb b) c ↔ emb (P.pi a b) = c)
        (IdxR : M → M → M → Prop) (hIdx : ∀ s j a, IdxR (emb s) (iota j) a ↔ emb (P.idx s j) = a)
        (U : Fin (n + 1) → Set (Fin 1 → M)) (Sat : Set (Fin 2 → M)) (f : ℕ) (s : α) :
        ((∃ t0 x y p a, IsNatAt Zr Sc 0 t0 ∧ ![x] ∈ Om ∧ ![y] ∈ Om ∧ ![x, y, p] ∈ NP ∧
            ![t0, p, iota f] ∈ NP ∧ IdxR (emb s) x a ∧ IdxR (emb s) y a) ∨
          (∃ t : Fin (n + 1), ∃ t1 tc x p a, IsNatAt Zr Sc 1 t1 ∧ IsNatAt Zr Sc t.1 tc ∧
            ![x] ∈ Om ∧ ![tc, x, p] ∈ NP ∧ ![t1, p, iota f] ∈ NP ∧
            IdxR (emb s) x a ∧ ![a] ∈ U t) ∨
          (∃ t2 x y z p1 p2 a b c, IsNatAt Zr Sc 2 t2 ∧ ![x] ∈ Om ∧ ![y] ∈ Om ∧ ![z] ∈ Om ∧
            ![y, z, p1] ∈ NP ∧ ![x, p1, p2] ∈ NP ∧ ![t2, p2, iota f] ∈ NP ∧
            IdxR (emb s) x a ∧ IdxR (emb s) y b ∧ IdxR (emb s) z c ∧ PiR a b c) ∨
          (∃ t3 g, IsNatAt Zr Sc 3 t3 ∧ ![g] ∈ Om ∧ ![t3, g, iota f] ∈ NP ∧
            ![g, emb s] ∉ Sat) ∨
          (∃ t4 g q p, IsNatAt Zr Sc 4 t4 ∧ ![g] ∈ Om ∧ ![q] ∈ Om ∧ ![g, q, p] ∈ NP ∧
            ![t4, p, iota f] ∈ NP ∧ ![g, emb s] ∈ Sat ∧ ![q, emb s] ∈ Sat) ∨
          (∃ t5 x g p s', IsNatAt Zr Sc 5 t5 ∧ ![x] ∈ Om ∧ ![g] ∈ Om ∧ ![x, g, p] ∈ NP ∧
            ![t5, p, iota f] ∈ NP ∧ Dom s' ∧
            (∀ j a, ![j] ∈ Om ∧ j ≠ x ∧ IdxR (emb s) j a → IdxR s' j a) ∧ ![g, s'] ∈ Sat)) ↔
        tClause (n + 1) P (fun t => {x | ![emb x] ∈ U t})
          (fun g s' => ![iota g, emb s'] ∈ Sat) f s :=
      have htg (c d : ℕ) {t p : M} (ht : IsNatAt Zr Sc c t) (hp : p = iota d)
          (hf : ![t, p, iota f] ∈ NP) : f = cPair c d :=
        hiotaInj ((hNPIff c d _).1 (hp ▸ (hNatIff c t).1 ht ▸ hf))
      or_congr
        ⟨fun ⟨_, x, y, _, a, ht, hx, hy, hp, hf, ha1, ha2⟩ => by
            obtain ⟨xi, rfl⟩ := (hOmIff x).1 hx; obtain ⟨yi, rfl⟩ := (hOmIff y).1 hy
            exact ⟨xi, yi, htg 0 _ ht ((hNPIff xi yi _).1 hp) hf,
              hemb (((hIdx s xi a).1 ha1).trans ((hIdx s yi a).1 ha2).symm)⟩,
          fun ⟨xi, yi, hf, hxy⟩ =>
            ⟨_, _, _, _, _, (hNatIff 0 _).2 rfl, hiotaOm xi, hiotaOm yi, hNPmem xi yi,
              hf ▸ hNPmem 0 _, (hIdx s xi _).2 rfl, (hIdx s yi _).2 (congrArg emb hxy.symm)⟩⟩
      (or_congr (exists_congr fun t =>
        ⟨fun ⟨_, _, x, _, a, ht, htc, hx, hp, hf, ha, hU⟩ => by
            obtain ⟨xi, rfl⟩ := (hOmIff x).1 hx
            exact ⟨xi, htg 1 _ ht ((hNPIff t.1 xi _).1 ((hNatIff t.1 _).1 htc ▸ hp)) hf,
              by change ![emb (P.idx s xi)] ∈ U t; rwa [(hIdx s xi a).1 ha]⟩,
          fun ⟨xi, hf, hU⟩ =>
            ⟨_, _, _, _, _, (hNatIff 1 _).2 rfl, (hNatIff t.1 _).2 rfl, hiotaOm xi,
              hNPmem t.1 xi, hf ▸ hNPmem 1 _, (hIdx s xi _).2 rfl, hU⟩⟩)
      (or_congr
        ⟨fun ⟨_, x, y, z, _, _, a, b, c, ht, hx, hy, hz, hp1, hp2, hf, ha, hb, hc, hpi⟩ => by
            obtain ⟨xi, rfl⟩ := (hOmIff x).1 hx; obtain ⟨yi, rfl⟩ := (hOmIff y).1 hy
            obtain ⟨zi, rfl⟩ := (hOmIff z).1 hz
            rw [← (hIdx s xi a).1 ha, ← (hIdx s yi b).1 hb, ← (hIdx s zi c).1 hc] at hpi
            exact ⟨xi, yi, zi, htg 2 _ ht ((hNPIff xi _ _).1 ((hNPIff yi zi _).1 hp1 ▸ hp2)) hf,
              hemb ((hPi _ _ _).1 hpi)⟩,
          fun ⟨xi, yi, zi, hf, hpi⟩ =>
            ⟨_, _, _, _, _, _, _, _, _, (hNatIff 2 _).2 rfl, hiotaOm xi, hiotaOm yi, hiotaOm zi,
              hNPmem yi zi, hNPmem xi _, hf ▸ hNPmem 2 _, (hIdx s xi _).2 rfl,
              (hIdx s yi _).2 rfl, (hIdx s zi _).2 rfl, (hPi _ _ _).2 (congrArg emb hpi)⟩⟩
      (or_congr
        ⟨fun ⟨_, g, ht, hg, hf, hns⟩ => by
            obtain ⟨gi, rfl⟩ := (hOmIff g).1 hg; exact ⟨gi, htg 3 gi ht rfl hf, hns⟩,
          fun ⟨gi, hf, hns⟩ =>
            ⟨_, _, (hNatIff 3 _).2 rfl, hiotaOm gi, hf ▸ hNPmem 3 gi, hns⟩⟩
      (or_congr
        ⟨fun ⟨_, g, q, _, ht, hg, hq, hp, hf, h1, h2⟩ => by
            obtain ⟨gi, rfl⟩ := (hOmIff g).1 hg; obtain ⟨qi, rfl⟩ := (hOmIff q).1 hq
            exact ⟨gi, qi, htg 4 _ ht ((hNPIff gi qi _).1 hp) hf, h1, h2⟩,
          fun ⟨gi, qi, hf, h1, h2⟩ =>
            ⟨_, _, _, _, (hNatIff 4 _).2 rfl, hiotaOm gi, hiotaOm qi, hNPmem gi qi,
              hf ▸ hNPmem 4 _, h1, h2⟩⟩
        ⟨fun ⟨_, x, g, _, _, ht, hx, hg, hp, hf, hsD, hup, hs'⟩ => by
            obtain ⟨xi, rfl⟩ := (hOmIff x).1 hx; obtain ⟨gi, rfl⟩ := (hOmIff g).1 hg
            obtain ⟨s', rfl⟩ := (hDom _).1 hsD
            exact ⟨xi, gi, htg 5 _ ht ((hNPIff xi gi _).1 hp) hf, s', fun j hj =>
              hemb ((hIdx s' j _).1 (hup (iota j) _
                ⟨hiotaOm j, fun he => hj (hiotaInj he), (hIdx s j _).2 rfl⟩)), hs'⟩,
          fun ⟨xi, gi, hf, s', hup, hs'⟩ =>
            ⟨_, _, _, _, emb s', (hNatIff 5 _).2 rfl, hiotaOm xi, hiotaOm gi, hNPmem xi gi,
              hf ▸ hNPmem 5 _, (hDom _).2 ⟨s', rfl⟩, fun j a ⟨hj, hne, hja⟩ => by
                obtain ⟨ji, rfl⟩ := (hOmIff j).1 hj
                exact (hIdx s' ji a).2 ((congrArg emb (hup ji fun he => hne (he ▸ rfl))).trans
                  ((hIdx s ji a).1 hja)), hs'⟩⟩))))
    have hRelTarM (U : Fin (n + 1) → Set (Fin 1 → M)) (Sat : Set (Fin 2 → M)) :
        RelTarskiM henv (n + 1) U Sat ↔
          IsTTable (n + 1) PM (fun t => {x | ![x] ∈ U t}) (fun f s => ![iota f, s] ∈ Sat) := by
      have hs (f : ℕ) (s : M) : RelTarskiMClause henv (n + 1) U Sat (iota f) s ↔ _ :=
        (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl
          (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
            exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
              and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
                ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)))))).trans
          (hTarStep PM id Function.injective_id (fun _ => True) (fun y => ⟨fun _ => ⟨y, rfl⟩,
            fun _ => trivial⟩) (fun a b c => ![a, b, c] ∈ MPi) hMPiff
            (fun s j a => ![s, j, a] ∈ MIdx) hMIiff U Sat f s)
      exact ⟨fun h f s => (h (iota f) s (hiotaOm f)).trans (hs f s),
        fun h f₀ s hf₀ => let ⟨f, hf⟩ := (hOmIff f₀).1 hf₀; hf ▸ (h f s).trans (hs f s).symm⟩
    have hRelTarD (k : ℕ) (U : Fin (n + 1) → Set (Fin 1 → M)) (Sat : Set (Fin 2 → M)) :
        RelTarskiD henv (n + 1) (iota k) U Sat ↔
          IsTTable (n + 1) (PD0 k) (fun t => {x : D k | ![x.1] ∈ U t})
            (fun f (s : D k) => ![iota f, s.1] ∈ Sat) := by
      have hs := hTarStep (PD0 k) Subtype.val Subtype.val_injective (· ∈ D k)
        (fun y => ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨a, h⟩ => h ▸ a.2⟩)
        (fun a b c => ![iota k, a, b, c] ∈ DPi)
        (fun a b c => ⟨fun h => ((hDPTot _ a.1 b.1 ⟨hiotaOm k, a.2, b.2⟩).choose_spec.2.2 c h).symm,
          fun h => h ▸ (hDPTot _ a.1 b.1 ⟨hiotaOm k, a.2, b.2⟩).choose_spec.2.1⟩)
        (fun s j a => ![iota k, s, j, a] ∈ DIdx)
        (fun s j a => ⟨fun h => ((hDXTot _ s.1 _ ⟨hiotaOm k, s.2, hiotaOm j⟩).choose_spec.2.2
            a h).symm,
          fun h => h ▸ (hDXTot _ s.1 _ ⟨hiotaOm k, s.2, hiotaOm j⟩).choose_spec.2.1⟩) U Sat
      exact ⟨fun h f s => (h (iota f) s.1 ⟨hiotaOm f, s.2⟩).trans (hs f s),
        fun h f₀ s₀ ⟨hf₀, hs₀⟩ =>
          let ⟨f, hf⟩ := (hOmIff f₀).1 hf₀; hf ▸ (h f ⟨s₀, hs₀⟩).trans (hs f ⟨s₀, hs₀⟩).symm⟩
    have hpairUniq (k e : ℕ) {kd e' : M}
        (h : ![kd] ∈ Om ∧ ![e'] ∈ Om ∧ ![kd, e', iota (cPair k e)] ∈ NP) :
        kd = iota k ∧ e' = iota e := by
      obtain ⟨k', rfl⟩ := (hOmIff kd).1 h.1; obtain ⟨e'', rfl⟩ := (hOmIff e').1 h.2.1
      obtain ⟨h1, h2⟩ := cPair_injective (hiotaInj ((hNPIff k' e'' _).1 h.2.2).symm)
      exact ⟨h1 ▸ rfl, h2 ▸ rfl⟩
    have hZ {α : Type} (P : PData α) (e : ℕ) (emb : α → M) (hemb : Function.Injective emb)
        {Q : BlocksEnv M (tBlocks n) → Prop}
        (hQ : ∀ B, Q B ↔ if n % 2 = 0 then
            IsTTable (n + 1) P (fun t => {x | ![emb x] ∈ tU n B t})
              (fun f x => ![iota f, emb x] ∈ tSat n B) ∧ ∀ x, ![iota e, emb x] ∈ tSat n B
          else IsTTable (n + 1) P (fun t => {x | ![emb x] ∈ tU n B t})
              (fun f x => ![iota f, emb x] ∈ tSat n B) → ∀ x, ![iota e, emb x] ∈ tSat n B) :
        evB true (tBlocks n) Q ↔ e ∈ pthSet (n + 1) P := by
      have hc : ∀ {k₁ k₂} (hk : k₁ = k₂) (U₁ : Fin k₁ → Set α) (U₂ : Fin k₂ → Set α),
          (∀ t, U₁ t = U₂ (Fin.cast hk t)) →
          (∀ S, IsTTable k₁ P U₁ S ↔ IsTTable k₂ P U₂ S) ∧
          ((∀ x, tTable k₁ P U₁ e x) ↔ (∀ x, tTable k₂ P U₂ e x)) := by
        intro _ _ hk _ _ heq; cases hk; cases funext heq; exact ⟨fun _ => Iff.rfl, Iff.rfl⟩
      have h0 (H : Fin (n + 1) → Set α) (t : Fin (0 + (n + 1))) :
          (if h : t.1 < 0 then (Fin.elim0 : Fin 0 → Set α) ⟨t.1, h⟩
           else H ⟨t.1 - 0, by omega⟩) = H (Fin.cast (Nat.zero_add _) t) :=
        dif_neg (Nat.not_lt_zero t.1)
      refine (evalBlocks_congr true (tBlocks n) fun B => (hQ B).trans ?_).trans
        ((tarskiBlocks_emb_iff emb hemb P e iota hiotaInj n true 0 Fin.elim0).trans
          (evalAlt_congr true (n + 1) fun H => (hc (Nat.zero_add _) _ H (h0 H)).2))
      let FB (t : Fin (n + 1)) : Set α := {x | ![emb x] ∈ tU n B t}
      have hT := (hc (Nat.zero_add _) _ FB (h0 FB)).1 (fun f x => ![iota f, emb x] ∈ tSat n B)
      by_cases hp : n % 2 = 0
      · simp only [↓reduceIte, hp]; exact and_congr_left fun _ => hT.symm
      · simp only [↓reduceIte, hp]; exact imp_congr_left hT.symm
    have hMiff (k e : ℕ) : relTruthM n henv (iota (cPair k e)) ↔ e ∈ pthSet (n + 1) PM :=
      hZ PM e id Function.injective_id fun B => by
        have hg : (∀ kd e' s, ![kd] ∈ Om ∧ ![e'] ∈ Om ∧ ![kd, e', iota (cPair k e)] ∈ NP →
            ![e', s] ∈ tSat n B) ↔ ∀ s, ![iota e, s] ∈ tSat n B :=
          ⟨fun h s => h _ _ s ⟨hiotaOm k, hiotaOm e, hNPmem k e⟩,
            fun h _ _ s h3 => (hpairUniq k e h3).2 ▸ h s⟩
        by_cases hp : n % 2 = 0
        · simp only [↓reduceIte, hp]; exact and_congr (hRelTarM _ _) hg
        · simp only [↓reduceIte, hp]; exact imp_congr (hRelTarM _ _) hg
    have hDiff (k e : ℕ) : relTruthD n henv (iota (cPair k e)) ↔ e ∈ pthSet (n + 1) (PD0 k) :=
      hZ (PD0 k) e Subtype.val Subtype.val_injective fun B => by
        have ht : (∀ kd e', ![kd] ∈ Om ∧ ![e'] ∈ Om ∧ ![kd, e', iota (cPair k e)] ∈ NP →
            RelTarskiD henv (n + 1) kd (tU n B) (tSat n B)) ↔ _ :=
          ⟨fun h => (hRelTarD k _ _).1 (h _ _ ⟨hiotaOm k, hiotaOm e, hNPmem k e⟩),
            fun h _ _ h3 => (hpairUniq k e h3).1 ▸ (hRelTarD k _ _).2 h⟩
        have hg : (∀ kd e' s, ![kd] ∈ Om ∧ ![e'] ∈ Om ∧ ![kd, e', iota (cPair k e)] ∈ NP ∧
            ![kd, s] ∈ Dr → ![e', s] ∈ tSat n B) ↔ ∀ s : D k, ![iota e, s.1] ∈ tSat n B :=
          ⟨fun h s => h _ _ s.1 ⟨hiotaOm k, hiotaOm e, hNPmem k e, s.2⟩,
            fun h _ _ s ⟨h1, h2, h3, h4⟩ => by
              obtain ⟨rfl, rfl⟩ := hpairUniq k e ⟨h1, h2, h3⟩; exact h ⟨s, h4⟩⟩
        by_cases hp : n % 2 = 0
        · simp only [↓reduceIte, hp]; exact and_congr ht hg
        · simp only [↓reduceIte, hp]; exact imp_congr ht hg
    exact ⟨iota, PM, D, PD0, hOmIff, hz₀, hiotaSc, fun _ _ => Iff.rfl,
      fun a b => (hMPTot a b).choose_spec.1,
      fun s j => (hMITot s (iota j) (hiotaOm j)).choose_spec.1,
      fun k a b => (hDPTot (iota k) a.1 b.1 ⟨hiotaOm k, a.2, b.2⟩).choose_spec.2.1,
      fun k s j => (hDXTot (iota k) s.1 (iota j) ⟨hiotaOm k, s.2, hiotaOm j⟩).choose_spec.2.1,
      hκinf, hκmono, hκpow, hcardM, hMiff, hDiff⟩

private theorem mkReflHdr_spec {M : Type} (PM : PData M) (κ : ℕ → Cardinal.{0})
    (hmono : StrictMono κ) (D : ℕ → Set M) (hDsub : ∀ {a b}, a ≤ b → D a ⊆ D b)
    (hDcard : ∀ k, Cardinal.mk (D k) = κ k) (PDk : ∀ k, PData (D k)) (emb : ℕ ↪ M)
    (df : ∀ k, D k → D k) (dy₀ : ∀ k, D k) (hdfInj : ∀ k, Function.Injective (df k))
    (hdfNo : ∀ k x, df k x ≠ dy₀ k) (eGm : M ≃ (ℕ → (⋃ k, D k : Set M)))
    (eGD : ∀ k, D k ≃ (ℕ → D k)) :
    RSpec (M := M)
      ({g | ∃ k, emb k = g 0}, ({g | g 0 = emb 0},
        ({g | ∃ k, g 0 = emb k ∧ g 1 = emb (k + 1)},
        ({g | ∃ a b, g 0 = emb a ∧ g 1 = emb b ∧ g 2 = emb (cPair a b)},
        ({g | ∃ k, g 0 = emb k ∧ g 1 ∈ D k},
        ({g | ∃ (k : ℕ) (hx : g 1 ∈ D k), g 0 = emb k ∧ g 2 = (df k ⟨g 1, hx⟩).1},
        ({g | ∃ j, g 1 = emb j ∧ g 2 = (eGm (g 0) j).1},
        ({g | ∃ (k j : ℕ) (hx : g 1 ∈ D k),
            g 0 = emb k ∧ g 2 = emb j ∧ g 3 = (eGD k ⟨g 1, hx⟩ j).1},
        ({g | PM.pi (g 0) (g 1) = g 2},
        ({g | ∃ j, g 1 = emb j ∧ PM.idx (g 0) j = g 2},
        ({g | ∃ (k : ℕ) (ha : g 1 ∈ D k) (hb : g 2 ∈ D k),
            g 0 = emb k ∧ ((PDk k).pi ⟨g 1, ha⟩ ⟨g 2, hb⟩).1 = g 3},
        ({g | ∃ (k j : ℕ) (hs : g 1 ∈ D k),
            g 0 = emb k ∧ g 2 = emb j ∧ ((PDk k).idx ⟨g 1, hs⟩ j).1 = g 3}, ⟨⟩)))))))))))) := by
  let Om : Set (Fin 1 → M) := {g | ∃ k, emb k = g 0}
  let Dr : Set (Fin 2 → M) := {g | ∃ k, g 0 = emb k ∧ g 1 ∈ D k}
  let DU : Set M := ⋃ k, D k
  have hDUIff : ∀ y, (∃ a, ![a] ∈ Om ∧ ![a, y] ∈ Dr) ↔ y ∈ DU := fun y =>
    ⟨fun ⟨_, _, ⟨k', _, hy⟩⟩ => Set.mem_iUnion.2 ⟨k', hy⟩,
      fun h => let ⟨k, hk⟩ := Set.mem_iUnion.1 h; ⟨emb k, ⟨k, rfl⟩, ⟨k, rfl, hk⟩⟩⟩
  exact ⟨⟨emb 0, rfl, ⟨0, rfl⟩, fun _ h => h⟩,
    by rintro _ ⟨k, rfl⟩
       exact ⟨emb (k + 1), ⟨k + 1, rfl⟩, ⟨k, rfl, rfl⟩,
         fun _ ⟨k', hk', hc⟩ => by cases emb.injective hk'; exact hc⟩,
    by rintro _ _ ⟨_, rfl⟩ ⟨k, _, h⟩; exact Nat.succ_ne_zero k (emb.injective h.symm),
    by rintro _ _ _ ⟨_, _, ⟨k₁, rfl, h1⟩, ⟨k₂, rfl, h2⟩⟩
       rw [Nat.succ.inj (emb.injective (h1.symm.trans h2))],
    fun Xr ⟨h0, hs⟩ a ⟨k, hk⟩ =>
      (show emb k = a from hk) ▸ Nat.rec (motive := fun j => ![emb j] ∈ Xr)
        (h0 _ rfl) (fun j ih => hs _ _ ⟨⟨j, rfl⟩, ih, ⟨j, rfl, rfl⟩⟩) k,
    by rintro _ _ ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
       exact ⟨emb (cPair a b), ⟨_, rfl⟩, ⟨a, b, rfl, rfl, rfl⟩,
         fun _ ⟨a', b', ha, hb, hc⟩ => by
           cases emb.injective ha; cases emb.injective hb; exact hc⟩,
    by rintro _ rfl; exact ⟨0, 0, rfl, rfl, rfl⟩,
    by rintro _ _ _ _ _ ⟨rfl, _, ⟨b, rfl, rfl⟩, ⟨b', z', hb, hz, rfl⟩, ⟨c', hc, rfl⟩⟩
       cases emb.injective hb; cases emb.injective hz; cases emb.injective hc
       exact ⟨0, b + 1, rfl, rfl, congrArg emb (cPair_zero_succ b).symm⟩,
    by rintro _ _ _ _ _ _ ⟨_, _, ⟨a, rfl, rfl⟩, ⟨b, rfl, rfl⟩,
         ⟨a', sb', ha, hsb, rfl⟩, ⟨c', hc, rfl⟩⟩
       cases emb.injective ha; cases emb.injective hsb; cases emb.injective hc
       exact ⟨a + 1, b, rfl, rfl, congrArg emb (cPair_succ_left a b).symm⟩,
    by rintro _ _ x ⟨_, ⟨k, rfl, rfl⟩, ⟨k', hk', hx⟩⟩
       cases emb.injective hk'; exact ⟨k + 1, rfl, hDsub (Nat.le_succ k) hx⟩,
    by rintro _ x ⟨_, ⟨k, rfl, hx⟩⟩
       exact ⟨(df k ⟨x, hx⟩).1, ⟨k, rfl, (df k ⟨x, hx⟩).2⟩, ⟨k, hx, rfl, rfl⟩,
         fun _ ⟨k', _, hk', hz⟩ => by cases emb.injective hk'; exact hz⟩,
    by rintro _ x₁ x₂ _ ⟨_, _, _, ⟨k₁, hx₁, rfl, hy₁⟩, ⟨k₂, hx₂, hk, hy₂⟩⟩
       cases emb.injective hk
       exact congrArg Subtype.val (hdfInj k₁ (a₁ := ⟨x₁, hx₁⟩) (a₂ := ⟨x₂, hx₂⟩)
         (Subtype.ext (hy₁.symm.trans hy₂))),
    by rintro _ ⟨k, rfl⟩
       refine ⟨(dy₀ k).1, ⟨k, rfl, (dy₀ k).2⟩, fun x _ ⟨k', hx', hk', hy⟩ => ?_⟩
       cases emb.injective hk'; exact hdfNo k ⟨x, hx'⟩ (Subtype.ext hy.symm),
    by rintro Hr _ _ ⟨_, ⟨k, rfl, rfl⟩⟩ htot
       by_contra hno
       have hsurj : ∀ y : D (k + 1), ∃ x : D k, ![x.1, y.1] ∈ Hr := fun y =>
         Classical.byContradiction fun hne =>
           hno ⟨y.1, ⟨k + 1, rfl, y.2⟩, fun x ⟨k', hk', hx⟩ hxy => by
             cases emb.injective hk'; exact hne ⟨⟨x, hx⟩, hxy⟩⟩
       have hle : Cardinal.mk (D (k + 1)) ≤ Cardinal.mk (D k) := by
         choose g hg using hsurj
         refine Cardinal.mk_le_of_injective (f := g) fun y₁ y₂ heq => Subtype.ext ?_
         have h1 := (htot (g y₁).1 ⟨k, rfl, (g y₁).2⟩).choose_spec.2 y₁.1 (hg y₁)
         have h2 := (htot (g y₁).1 ⟨k, rfl, (g y₁).2⟩).choose_spec.2 y₂.1 (heq ▸ hg y₂)
         exact h1.trans h2.symm
       rw [hDcard, hDcard] at hle
       exact not_lt_of_ge hle (hmono (Nat.lt_succ_self k)),
    by rintro x _ ⟨j, rfl⟩
       exact ⟨(eGm x j).1, (hDUIff _).2 (eGm x j).2, ⟨j, rfl, rfl⟩,
         fun _ ⟨j', hj', hz⟩ => by cases emb.injective hj'; exact hz⟩,
    by intro x₁ x₂ h
       refine eGm.injective (funext fun j => Subtype.ext ?_)
       obtain ⟨j', hj', hy⟩ := (h (emb j) (eGm x₁ j).1 ⟨j, rfl⟩).1 ⟨j, rfl, rfl⟩
       cases emb.injective hj'; exact hy,
    by intro Gr htot
       have hsel : ∀ j : ℕ, ∃ z : DU,
           ![emb j, z.1] ∈ Gr ∧ ∀ y : M, ![emb j, y] ∈ Gr → y = z.1 := fun j => by
         obtain ⟨y, hy1, hy2, hy3⟩ := htot (emb j) ⟨j, rfl⟩
         exact ⟨⟨y, (hDUIff y).1 hy1⟩, hy2, hy3⟩
       choose f hf using hsel
       refine ⟨eGm.symm f, fun a y ha => ?_⟩
       obtain ⟨j, rfl⟩ := ha
       have hfx : (eGm (eGm.symm f) j).1 = (f j).1 :=
         congrArg Subtype.val (congrFun (eGm.apply_symm_apply f) j)
       exact ⟨fun ⟨j', hj', hy⟩ => by
           cases emb.injective hj'
           have hyj : y = (f j).1 := hy.trans hfx; rw [hyj]; exact (hf j).1,
         fun hy => ⟨j, rfl, ((hf j).2 y hy).trans hfx.symm⟩⟩,
    by rintro _ x _ ⟨_, ⟨k, rfl, hx⟩, ⟨j, rfl⟩⟩
       exact ⟨(eGD k ⟨x, hx⟩ j).1, ⟨k, rfl, (eGD k ⟨x, hx⟩ j).2⟩, ⟨k, j, hx, rfl, rfl, rfl⟩,
         fun _ ⟨k', j', _, hk', hj', hz⟩ => by
           cases emb.injective hk'; cases emb.injective hj'; exact hz⟩,
    by rintro _ x₁ x₂ ⟨_, ⟨k, rfl, hx₁⟩, ⟨k', hk', hx₂⟩⟩ h
       cases emb.injective hk'
       refine congrArg Subtype.val ((eGD k).injective (a₁ := ⟨x₁, hx₁⟩) (a₂ := ⟨x₂, hx₂⟩)
         (funext fun j => Subtype.ext ?_))
       obtain ⟨k₁, j₁, _, hk₁, hj₁, hy⟩ :=
         (h (emb j) (eGD k ⟨x₁, hx₁⟩ j).1 ⟨j, rfl⟩).1 ⟨k, j, hx₁, rfl, rfl, rfl⟩
       cases emb.injective hk₁; cases emb.injective hj₁; exact hy,
    by rintro GDr _ ⟨k, rfl⟩ htot
       have hDmem : ∀ y, ![emb k, y] ∈ Dr → y ∈ D k := fun y ⟨k', hk', hy⟩ => by
         cases emb.injective hk'; exact hy
       have hsel : ∀ j : ℕ, ∃ z : D k,
           ![emb j, z.1] ∈ GDr ∧ ∀ y : M, ![emb j, y] ∈ GDr → y = z.1 := fun j => by
         obtain ⟨y, hy1, hy2, hy3⟩ := htot (emb j) ⟨j, rfl⟩
         exact ⟨⟨y, hDmem y hy1⟩, hy2, hy3⟩
       choose f hf using hsel
       refine ⟨((eGD k).symm f).1, ⟨k, rfl, ((eGD k).symm f).2⟩, fun a y ha => ?_⟩
       obtain ⟨j, rfl⟩ := ha
       have hfx : (eGD k ((eGD k).symm f) j).1 = (f j).1 :=
         congrArg Subtype.val (congrFun ((eGD k).apply_symm_apply f) j)
       exact ⟨fun ⟨k', j', _, hk', hj', hy⟩ => by
           cases emb.injective hk'; cases emb.injective hj'
           have hyj : y = (f j).1 := hy.trans hfx; rw [hyj]; exact (hf j).1,
         fun hy => ⟨k, j, ((eGD k).symm f).2, rfl, rfl, ((hf j).2 y hy).trans hfx.symm⟩⟩,
    by exact fun a b => ⟨PM.pi a b, rfl, fun _ h => h.symm⟩,
    by exact fun _ _ _ _ _ ⟨h1, h2⟩ => PM.pi_inj _ _ _ _ (h1.trans h2.symm),
    by exact fun c => PM.pi_surj c,
    by rintro s _ ⟨j, rfl⟩
       exact ⟨PM.idx s j, ⟨j, rfl, rfl⟩,
         fun _ ⟨j', hj', hb⟩ => by cases emb.injective hj'; exact hb.symm⟩,
    by rintro a b c z ⟨hc, hz⟩
       have hc' : PM.pi a b = c := hc; have hz' : z = emb 0 := hz; rw [← hc', hz']
       exact ⟨0, rfl, PM.idx_zero a b⟩,
    by rintro a b c _ si d ⟨hc, _, ⟨j, rfl, hsi⟩, ⟨j', hj', hd⟩⟩
       have hc' : PM.pi a b = c := hc; have hs' : si = emb (j + 1) := hsi
       rw [← hc', hs']; cases emb.injective hj'
       exact ⟨j + 1, rfl, (PM.idx_succ a b j).trans hd⟩,
    by rintro _ a b ⟨_, ⟨k, rfl, ha⟩, ⟨k', hk', hb⟩⟩
       cases emb.injective hk'
       let c := (PDk k).pi ⟨a, ha⟩ ⟨b, hb⟩
       exact ⟨c.1, ⟨k, rfl, c.2⟩, ⟨k, ha, hb, rfl, rfl⟩,
         fun d ⟨k₁, ha₁, hb₁, hk₁, hd⟩ => by
           cases emb.injective hk₁; exact (show c.1 = d from hd).symm⟩,
    by rintro _ a₁ b₁ a₂ b₂ _ ⟨_, _, _, _, _, ⟨k, ha₁, hb₁, rfl, h1⟩, ⟨k', ha₂, hb₂, hk', h2⟩⟩
       cases emb.injective hk'
       obtain ⟨e1, e2⟩ := (PDk k).pi_inj ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ ⟨a₂, ha₂⟩ ⟨b₂, hb₂⟩
         (Subtype.ext (h1.trans h2.symm))
       exact ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩,
    by rintro _ c ⟨_, ⟨k, rfl, hc⟩⟩
       obtain ⟨a, b, hab⟩ := (PDk k).pi_surj ⟨c, hc⟩
       exact ⟨a.1, b.1, ⟨k, rfl, a.2⟩, ⟨k, rfl, b.2⟩, ⟨k, a.2, b.2, rfl, congrArg Subtype.val hab⟩⟩,
    by rintro _ s _ ⟨_, ⟨k, rfl, hs⟩, ⟨j, rfl⟩⟩
       let a := (PDk k).idx ⟨s, hs⟩ j
       exact ⟨a.1, ⟨k, rfl, a.2⟩, ⟨k, j, hs, rfl, rfl, rfl⟩,
         fun b ⟨k', j', hs', hk', hj', hb⟩ => by
           cases emb.injective hk'; cases emb.injective hj'; exact (show a.1 = b from hb).symm⟩,
    by rintro _ a b c z ⟨_, _, _, ⟨k, ha, hb, rfl, hc⟩, hz⟩
       change z = emb 0 at hz; change ((PDk k).pi ⟨a, ha⟩ ⟨b, hb⟩).1 = c at hc; rw [← hc, hz]
       exact ⟨k, 0, ((PDk k).pi ⟨a, ha⟩ ⟨b, hb⟩).2, rfl, rfl,
         congrArg Subtype.val ((PDk k).idx_zero ⟨a, ha⟩ ⟨b, hb⟩)⟩,
    by rintro _ a b c _ si d ⟨_, _, _, ⟨k, ha, hb, rfl, hc⟩, _, ⟨j, rfl, hsi⟩,
         ⟨k', j', _, hk', hj', hd⟩⟩
       change si = emb (j + 1) at hsi; change ((PDk k).pi ⟨a, ha⟩ ⟨b, hb⟩).1 = c at hc
       rw [← hc, hsi]
       cases emb.injective hk'; cases emb.injective hj'
       exact ⟨k, j + 1, ((PDk k).pi ⟨a, ha⟩ ⟨b, hb⟩).2, rfl, rfl,
         (congrArg Subtype.val ((PDk k).idx_succ ⟨a, ha⟩ ⟨b, hb⟩ j)).trans hd⟩⟩

private theorem exists_reflHdr_iff (n : ℕ) (M : Type) [Nonempty M] :
    (∃ henv : RelEnv M rHdr, RSpec henv ∧
      (∀ i, ![i] ∈ henv.get ⟨0, rLt rfl⟩ →
        (relTruthD n henv i → relTruthM n henv i)) ∧
      (∀ i, ![i] ∈ henv.get ⟨0, rLt rfl⟩ →
        (relTruthM n henv i → relTruthD n henv i))) ↔
    ReflCardProp n M := by
  refine ⟨fun ⟨henv, hspec, hfwd, hbwd⟩ => ?_,
    fun ⟨PM, κ, PD, hinf, hmono, hpow, hcardM, hpth⟩ => ?_⟩
  · obtain ⟨iota, PM, D, PD0, hOmIff, _, _, _, _, _, _, _,
      hκinf, hκmono, hκpow, hcardM, hMiff, hDiff⟩ := rSpec_decode n henv hspec
    let κ (k : ℕ) : Cardinal.{0} := Cardinal.mk (D k)
    have hpth0 : ∀ k, pthSet (n + 1) (PD0 k) = pthSet (n + 1) PM := fun k => Set.ext fun e =>
      ⟨fun h => (hMiff k e).1 (hfwd _ ((hOmIff _).2 ⟨_, rfl⟩) ((hDiff k e).2 h)),
        fun h => (hDiff k e).1 (hbwd _ ((hOmIff _).2 ⟨_, rfl⟩) ((hMiff k e).2 h))⟩
    let eOut (k : ℕ) := Classical.choice (Cardinal.eq.1 (Cardinal.mk_out (κ k)).symm)
    exact ⟨PM, κ, fun k => transportPD (eOut k) (PD0 k), hκinf, hκmono, hκpow, hcardM,
      fun k => (pthSet_transportPD (n + 1) (eOut k) (PD0 k)).trans (hpth0 k)⟩
  · -- Reverse direction: build `henv : RelEnv M rHdr` from `(PM, κ, PD)`:
    let lam : Cardinal.{0} := ⨆ k, κ k
    have hlamInf : Cardinal.aleph0 ≤ lam :=
      le_trans (hinf 0) (le_ciSup (Cardinal.bddAbove_of_small) 0)
    have hMge : lam ≤ Cardinal.mk M := by
      rw [hcardM]
      exact Cardinal.self_le_power lam Cardinal.one_le_aleph0
    have hMInf : Infinite M := Cardinal.infinite_iff.2 (le_trans hlamInf hMge)
    obtain ⟨rM, hwoM, hrM⟩ := Cardinal.exists_ord_eq M
    have hκle : ∀ k, κ k ≤ Cardinal.mk M := fun k =>
      le_trans (le_ciSup Cardinal.bddAbove_of_small k) hMge
    let D (k : ℕ) : Set M := {x : M | @Ordinal.typein M rM hwoM x < (κ k).ord}
    have hDsub : ∀ {a b}, a ≤ b → D a ⊆ D b := fun hab _ hx =>
      lt_of_lt_of_le (show @Ordinal.typein M rM hwoM _ < _ from hx)
        (Cardinal.ord_le_ord.2 (hmono.monotone hab))
    have hDcard : ∀ k, Cardinal.mk (D k) = κ k :=
      fun k => @card_typein_lt_ord M rM hwoM hrM.symm (κ k) (hκle k)
    let eDkOut (k : ℕ) : (κ k).out ≃ D k :=
      Classical.choice (Cardinal.eq.1 ((Cardinal.mk_out (κ k)).trans (hDcard k).symm))
    let PDk (k : ℕ) := transportPD (eDkOut k) (PD k)
    have hPDkpth : ∀ k, pthSet (n + 1) (PDk k) = pthSet (n + 1) PM := fun k =>
      (pthSet_transportPD (n + 1) (eDkOut k) (PD k)).trans (hpth k)
    let emb : ℕ ↪ M := @Infinite.natEmbedding M hMInf
    let Om : Set (Fin 1 → M) := {g | ∃ k, emb k = g 0}
    let Zr : Set (Fin 1 → M) := {g | g 0 = emb 0}
    let Sc : Set (Fin 2 → M) := {g | ∃ k, g 0 = emb k ∧ g 1 = emb (k + 1)}
    let NP : Set (Fin 3 → M) := {g | ∃ a b, g 0 = emb a ∧ g 1 = emb b ∧ g 2 = emb (cPair a b)}
    let Dr : Set (Fin 2 → M) := {g | ∃ k, g 0 = emb k ∧ g 1 ∈ D k}
    have hDInfMap : ∀ k, ∃ (f : D k → D k) (y₀ : D k),
        Function.Injective f ∧ ∀ x, f x ≠ y₀ := fun k => by
      have _ : Infinite (D k) := Cardinal.infinite_iff.2 (by rw [hDcard k]; exact hinf k)
      let dEmb : ℕ ↪ D k := Infinite.natEmbedding (D k)
      classical
      let f : D k → D k := fun x => if h : ∃ m, dEmb m = x then dEmb (h.choose + 1) else x
      refine ⟨f, dEmb 0, fun x₁ x₂ heq => ?_, fun x heq => ?_⟩
      · simp only [f] at heq; split_ifs at heq with h1 h2 h2
        · rw [← h1.choose_spec, ← h2.choose_spec, Nat.succ.inj (dEmb.injective heq)]
        · exact False.elim (h2 ⟨h1.choose + 1, heq⟩)
        · exact False.elim (h1 ⟨h2.choose + 1, heq.symm⟩)
        · exact heq
      · simp only [f] at heq; split_ifs at heq with h1
        · exact Nat.succ_ne_zero h1.choose (dEmb.injective heq)
        · exact h1 ⟨0, heq.symm⟩
    choose df dy₀ hdfInj hdfNo using hDInfMap
    let DInf : Set (Fin 3 → M) :=
      {g | ∃ (k : ℕ) (hx : g 1 ∈ D k), g 0 = emb k ∧ g 2 = (df k ⟨g 1, hx⟩).1}
    let DU : Set M := ⋃ k, D k
    have hDUc : Cardinal.mk DU = lam := by
      refine le_antisymm ?_ (ciSup_le fun k =>
        (hDcard k).symm.trans_le (Cardinal.mk_le_mk_of_subset fun _ hx => Set.mem_iUnion.2 ⟨k, hx⟩))
      have hsurj : Function.Surjective
          (fun p : Σ k : ℕ, D k => (⟨p.2.1, Set.mem_iUnion.2 ⟨p.1, p.2.2⟩⟩ : DU)) :=
        fun ⟨x, hxu⟩ => let ⟨k, hx⟩ := Set.mem_iUnion.1 hxu; ⟨⟨k, ⟨x, hx⟩⟩, rfl⟩
      have hsum : Cardinal.sum (fun k => Cardinal.mk (D k)) ≤ Cardinal.aleph0 * lam := by
        have hs := Cardinal.sum_le_sum (fun k => Cardinal.mk (D k)) (fun _ : ℕ => lam)
          fun k => (hDcard k).trans_le (le_ciSup Cardinal.bddAbove_of_small k)
        rwa [Cardinal.sum_const', Cardinal.mk_nat] at hs
      calc Cardinal.mk DU ≤ Cardinal.mk (Σ k : ℕ, D k) := Cardinal.mk_le_of_surjective hsurj
        _ = Cardinal.sum (fun k => Cardinal.mk (D k)) := Cardinal.mk_sigma _
        _ ≤ Cardinal.aleph0 * lam := hsum
        _ = lam := by
          rw [Cardinal.mul_eq_max le_rfl hlamInf, max_eq_right hlamInf]
    have hGmC : Nonempty (M ≃ (ℕ → DU)) := Cardinal.eq.1 (by
      rw [hcardM, Cardinal.mk_arrow, Cardinal.mk_nat, hDUc]; simp only [Cardinal.lift_id]; rfl)
    let eGm : M ≃ (ℕ → DU) := Classical.choice hGmC
    let Gam : Set (Fin 3 → M) := {g | ∃ j, g 1 = emb j ∧ g 2 = (eGm (g 0) j).1}
    have hGDC : ∀ k, Nonempty (D k ≃ (ℕ → D k)) := fun k => Cardinal.eq.1 (by
      rw [Cardinal.mk_arrow, Cardinal.mk_nat, hDcard k]; simp only [Cardinal.lift_id, hpow k])
    let eGD (k : ℕ) : D k ≃ (ℕ → D k) := Classical.choice (hGDC k)
    let GamD : Set (Fin 4 → M) :=
      {g | ∃ (k j : ℕ) (hx : g 1 ∈ D k), g 0 = emb k ∧ g 2 = emb j ∧ g 3 = (eGD k ⟨g 1, hx⟩ j).1}
    let MPi : Set (Fin 3 → M) := {g | PM.pi (g 0) (g 1) = g 2}
    let MIdx : Set (Fin 3 → M) := {g | ∃ j, g 1 = emb j ∧ PM.idx (g 0) j = g 2}
    let DPi : Set (Fin 4 → M) :=
      {g | ∃ (k : ℕ) (ha : g 1 ∈ D k) (hb : g 2 ∈ D k),
        g 0 = emb k ∧ ((PDk k).pi ⟨g 1, ha⟩ ⟨g 2, hb⟩).1 = g 3}
    let DIdx : Set (Fin 4 → M) :=
      {g | ∃ (k j : ℕ) (hs : g 1 ∈ D k),
        g 0 = emb k ∧ g 2 = emb j ∧ ((PDk k).idx ⟨g 1, hs⟩ j).1 = g 3}
    let henv : RelEnv M rHdr :=
      (Om, (Zr, (Sc, (NP, (Dr, (DInf, (Gam, (GamD, (MPi, (MIdx, (DPi, (DIdx, ⟨⟩))))))))))))
    have hspec : RSpec henv :=
      mkReflHdr_spec PM κ hmono D hDsub hDcard PDk emb df dy₀ hdfInj hdfNo eGm eGD
    obtain ⟨iota, PM', D', PD0, hOmIff, hz0', hSc', hDr', hMP', hMX', hDP', hDX',
      _, _, _, _, hMiff, hDiff⟩ := rSpec_decode n henv hspec
    have hiota : ∀ k, iota k = emb k := fun k => by
      induction k with
      | zero => exact hz0'
      | succ k ih =>
        obtain ⟨k', hk', hs⟩ := hSc' k
        cases emb.injective (ih.symm.trans hk'); exact hs
    have hPMeq : PM' = PM := by
      cases PM' with | mk pi' idx' _ _ _ _ =>
      cases PM with | mk pi0 idx0 _ _ _ _ =>
      have h1 : pi' = pi0 := funext fun a => funext fun b => (hMP' a b).symm
      have h2 : idx' = idx0 := funext fun s => funext fun j => by
        obtain ⟨j', hj', hxj⟩ := hMX' s j
        cases emb.injective ((hiota j).symm.trans hj'); exact hxj.symm
      subst h1; subst h2; rfl
    have hDeq : ∀ k, D' k = D k := fun k => Set.ext fun x => (hDr' k x).trans
      ⟨fun ⟨k', hk', hx⟩ => by cases emb.injective ((hiota k).symm.trans hk'); exact hx,
        fun hx => ⟨k, hiota k, hx⟩⟩
    have hPDeq : ∀ k, pthSet (n + 1) (PD0 k) = pthSet (n + 1) (PDk k) := fun k => by
      let eD : D' k ≃ D k := Equiv.subtypeEquivRight (Set.ext_iff.mp (hDeq k))
      let PDt := transportPD eD (PD0 k)
      have hpt := pthSet_transportPD (n + 1) eD (PD0 k)
      have heq : PDt = PDk k := by
        have h1 : PDt.pi = (PDk k).pi := funext fun a => funext fun b => Subtype.ext (by
          obtain ⟨k', ha', hb', hk', hp⟩ := hDP' k (eD.symm a) (eD.symm b)
          cases emb.injective ((hiota k).symm.trans hk')
          exact (show ((PDk k).pi a b).1 =
            (eD ((PD0 k).pi (eD.symm a) (eD.symm b))).1 from hp).symm)
        have h2 : PDt.idx = (PDk k).idx := funext fun s => funext fun j => Subtype.ext (by
          obtain ⟨k', j', hs', hk', hj', hx⟩ := hDX' k (eD.symm s) j
          cases emb.injective ((hiota k).symm.trans hk')
          cases emb.injective ((hiota j).symm.trans hj')
          exact (show ((PDk k).idx s j).1 = (eD ((PD0 k).idx (eD.symm s) j)).1 from hx).symm)
        cases hPDt : PDt; cases hPK : PDk k; rw [hPDt, hPK] at h1 h2
        dsimp only at h1 h2; subst h1; subst h2; rfl
      exact hpt.symm.trans (heq ▸ rfl)
    have hEqAll : ∀ k e, relTruthD n henv (iota (cPair k e)) ↔
        relTruthM n henv (iota (cPair k e)) := fun k e =>
      (hDiff k e).trans (by rw [hPDeq k, hPDkpth k, ← hPMeq]; exact (hMiff k e).symm)
    refine ⟨henv, hspec, fun m hm => ?_, fun m hm => ?_⟩
    · obtain ⟨c, rfl⟩ := (hOmIff m).1 hm; obtain ⟨k, e, rfl⟩ := cPair_surjective c
      exact (hEqAll k e).1
    · obtain ⟨c, rfl⟩ := (hOmIff m).1 hm; obtain ⟨k, e, rfl⟩ := cPair_surjective c
      exact (hEqAll k e).2

private theorem exists_psiBlocks (n : ℕ) :
    ∃ (blocks : List (List ℕ)),
      blocks.length = n + 2 ∧
      (∀ bs ∈ blocks, ∀ r ∈ bs, 0 < r) ∧
      ∃ (mat : NFO (bCtx blocks [])),
        ∀ (M : Type) [Nonempty M],
          evB true blocks (fun B =>
            ∀ d : M, mat.eval (flatBEnv blocks B (empEnv M))
              (fun _ => d)) ↔
          ReflCardProp n M := by
  let pOm : CtxProj.{0} [1] rHdr := CtxProj.head.{0} 1 _
  have hfwd := mergeImplBlocks n true pOm (relTruthD_paramDef n) (relTruthM_paramDef n)
  have hbwd := mergeImplBlocks n true pOm (relTruthM_paramDef n) (relTruthD_paramDef n)
  have hhdr := padClosedBlockDef n rSpec_closedDef
  have hall := conjClosedBlockDef hhdr (conjClosedBlockDef hfwd hbwd)
  obtain ⟨blocks, hlen, hpos, mat, hmat⟩ := closeExistentialHeader reflHdrCtx_pos hall
  exact ⟨blocks, hlen, hpos, mat, fun M _ => (hmat M).trans (exists_reflHdr_iff n M)⟩

/-! ## Section 10: `(2^{ℵ₀})⁺` Cofinality Stabilization and Main Hierarchy Theorems -/

private noncomputable def muCard : Ordinal.{0} → Cardinal.{0} := fun o =>
  Ordinal.limitRecOn o
    ((2 : Cardinal.{0}) ^ Cardinal.aleph0)
    (fun _ c => (2 : Cardinal.{0}) ^ c)
    (fun γ _ f => (⨆ η : Set.Iio γ, f η.1 η.2) ^ Cardinal.aleph0)

private theorem muCard_zero : muCard 0 = (2 : Cardinal.{0}) ^ Cardinal.aleph0 :=
  Ordinal.limitRecOn_zero _ _ _

private theorem muCard_succ (o : Ordinal.{0}) :
    muCard (o + 1) = (2 : Cardinal.{0}) ^ muCard o :=
  Ordinal.limitRecOn_add_one o _ _ _

private theorem muCard_limit {γ : Ordinal.{0}} (hγ : Order.IsSuccLimit γ) :
    muCard γ = (⨆ η : Set.Iio γ, muCard η.1) ^ Cardinal.aleph0 :=
  Ordinal.limitRecOn_limit γ _ _ _ hγ

private theorem aleph0_le_muCard (o : Ordinal.{0}) : Cardinal.aleph0 ≤ muCard o := by
  induction o using Ordinal.limitRecOn with
  | zero =>
    rw [muCard_zero]
    exact (Cardinal.cantor Cardinal.aleph0).le
  | add_one o ih =>
    rw [muCard_succ]
    exact le_trans ih (Cardinal.cantor (muCard o)).le
  | limit γ hγ ih =>
    rw [muCard_limit hγ]
    have h0 : (0 : Ordinal.{0}) < γ := hγ.bot_lt
    have hle : muCard 0 ≤ ⨆ η : Set.Iio γ, muCard η.1 :=
      le_ciSup (f := fun η : Set.Iio γ => muCard η.1) Cardinal.bddAbove_of_small ⟨0, h0⟩
    exact le_trans (ih 0 h0)
      (le_trans hle (Cardinal.self_le_power _ Cardinal.one_le_aleph0))

private theorem muCard_pow_aleph0 (o : Ordinal.{0}) :
    muCard o ^ Cardinal.aleph0 = muCard o := by
  induction o using Ordinal.limitRecOn with
  | zero =>
    rw [muCard_zero, ← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl]
  | add_one o _ =>
    rw [muCard_succ, ← Cardinal.power_mul,
      Cardinal.mul_eq_max (aleph0_le_muCard o) le_rfl, max_eq_left (aleph0_le_muCard o)]
  | limit γ hγ _ =>
    rw [muCard_limit hγ, ← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl]

private theorem muCard_strictMono : StrictMono muCard := fun a b hab => by
  induction b using Ordinal.limitRecOn generalizing a with
  | zero => exact False.elim (not_lt_bot hab)
  | add_one b ih =>
    rw [muCard_succ]
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.1 hab) with hlt | rfl
    · exact lt_trans (ih a hlt) (Cardinal.cantor (muCard b))
    · exact Cardinal.cantor (muCard a)
  | limit γ hγ _ =>
    rw [muCard_limit hγ]
    have hs : a + 1 < γ := hγ.add_one_lt hab
    have h1 : muCard a < muCard (a + 1) := by
      rw [muCard_succ]; exact Cardinal.cantor (muCard a)
    have h2 : muCard (a + 1) ≤ ⨆ η : Set.Iio γ, muCard η.1 :=
      le_ciSup (f := fun η : Set.Iio γ => muCard η.1) Cardinal.bddAbove_of_small ⟨a + 1, hs⟩
    exact lt_of_lt_of_le h1
      (le_trans h2 (Cardinal.self_le_power _ Cardinal.one_le_aleph0))

private theorem muCard_omega_sup {ξ : ℕ → Ordinal.{0}} (hmono : StrictMono ξ) :
    muCard (⨆ k, ξ k) = (⨆ k, muCard (ξ k)) ^ Cardinal.aleph0 := by
  let δ : Ordinal.{0} := ⨆ k, ξ k
  have hbdd : BddAbove (Set.range ξ) := Ordinal.bddAbove_of_small
  have hltδ : ∀ k, ξ k < δ := fun k =>
    lt_of_lt_of_le (hmono (Nat.lt_succ_self k)) (le_ciSup hbdd (k + 1))
  have hlim : Order.IsSuccLimit δ :=
    ⟨fun hmin => not_lt_of_ge (hmin (hltδ 0).le) (hltδ 0),
     fun a hcov => not_le_of_gt hcov.lt
       (ciSup_le fun k => le_of_not_gt fun hgt => hcov.2 hgt (hltδ k))⟩
  rw [muCard_limit hlim]
  refine congrArg (· ^ Cardinal.aleph0) (le_antisymm ?_ ?_)
  · have _ : Nonempty (Set.Iio δ) := ⟨⟨ξ 0, hltδ 0⟩⟩
    refine ciSup_le fun ⟨η, hη⟩ => ?_
    have hex : ∃ k, η ≤ ξ k := by
      by_contra hno
      exact not_le_of_gt hη (ciSup_le fun k => le_of_not_ge fun h => hno ⟨k, h⟩)
    obtain ⟨k, hk⟩ := hex
    exact le_trans (muCard_strictMono.monotone hk) (le_ciSup (Cardinal.bddAbove_of_small) k)
  · exact ciSup_le fun k =>
      le_ciSup (f := fun η : Set.Iio δ => muCard η.1) Cardinal.bddAbove_of_small ⟨ξ k, hltδ k⟩

private theorem exists_monochromatic_omega_sup (χ : Ordinal.{0} → Set ℕ) :
    ∃ ξ : ℕ → Ordinal.{0}, StrictMono ξ ∧ ∀ k : ℕ, χ (ξ k) = χ (⨆ j, ξ j) := by
  let c : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.aleph0
  let Θ : Cardinal.{0} := Order.succ c
  have hcInf : Cardinal.aleph0 ≤ c := (Cardinal.cantor Cardinal.aleph0).le
  have hΘreg : Θ.IsRegular := Cardinal.isRegular_succ hcInf
  have hcardSet : Cardinal.mk (Set ℕ) < Θ := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact Order.lt_succ c
  have hcardNat : Cardinal.mk ℕ < Θ := by
    rw [Cardinal.mk_nat]
    exact lt_of_le_of_lt hcInf (Order.lt_succ c)
  have hΘlim : Order.IsSuccLimit Θ.ord :=
    Cardinal.isSuccLimit_ord (le_trans hcInf (Order.le_succ c))
  let Unb (t : Set ℕ) : Prop := ∀ α < Θ.ord, ∃ β, α < β ∧ β < Θ.ord ∧ χ β = t
  classical
  let boundOf : Set ℕ → Ordinal.{0} := fun t =>
    if h : ¬ Unb t then
      let hex : ∃ α < Θ.ord, ∀ β, α < β → β < Θ.ord → χ β ≠ t :=
        Classical.byContradiction fun hne => h fun α hα =>
          Classical.byContradiction fun hnb =>
            hne ⟨α, hα, fun β h1 h2 hc => hnb ⟨β, h1, h2, hc⟩⟩
      hex.choose
    else 0
  have hboundLt : ∀ t : Set ℕ, boundOf t < Θ.ord := fun t => by
    by_cases h : ¬ Unb t
    · have hex : ∃ α < Θ.ord, ∀ β, α < β → β < Θ.ord → χ β ≠ t :=
        Classical.byContradiction fun hne => h fun α hα =>
          Classical.byContradiction fun hnb =>
            hne ⟨α, hα, fun β h1 h2 hc => hnb ⟨β, h1, h2, hc⟩⟩
      simpa only [boundOf, dif_pos h] using hex.choose_spec.1
    · simp only [boundOf, dif_neg h, ← Cardinal.ord_zero]
      exact Cardinal.ord_lt_ord.2 (lt_of_lt_of_le Cardinal.aleph0_pos
        (le_trans hcInf (Order.le_succ c)))
  let γ₀ : Ordinal.{0} := ⨆ t : Set ℕ, boundOf t
  have hγ₀lt : γ₀ < Θ.ord := Ordinal.iSup_lt_of_lt_cof (by rwa [hΘreg.cof_ord]) hboundLt
  have hunb_of_gt : ∀ β, γ₀ < β → β < Θ.ord → Unb (χ β) := fun β h1 h2 => by
    by_contra hnu
    have hspec : boundOf (χ β) < Θ.ord ∧ ∀ η, boundOf (χ β) < η → η < Θ.ord → χ η ≠ χ β := by
      simp only [boundOf, dif_pos hnu]
      exact Classical.choose_spec (p := fun α =>
        α < Θ.ord ∧ ∀ η, α < η → η < Θ.ord → χ η ≠ χ β) _
    have hlt : boundOf (χ β) < β :=
      lt_of_le_of_lt (le_ciSup (Ordinal.bddAbove_of_small) (χ β)) h1
    exact hspec.2 β hlt h2 rfl
  let sample (α : Ordinal.{0}) (hα : α < Θ.ord) (t : Set ℕ) : Ordinal.{0} :=
    if ht : Unb t then (ht α hα).choose else α
  have hsampleLt : ∀ α (hα : α < Θ.ord) t, sample α hα t < Θ.ord := fun α hα t => by
    dsimp only [sample]
    split_ifs with ht
    · exact (ht α hα).choose_spec.2.1
    · exact hα
  let step : {α : Ordinal.{0} // α < Θ.ord} → {α : Ordinal.{0} // α < Θ.ord} := fun ⟨α, hα⟩ =>
    ⟨Order.succ (⨆ t : Set ℕ, sample α hα t),
      hΘlim.succ_lt (Ordinal.iSup_lt_of_lt_cof (by rwa [hΘreg.cof_ord]) (hsampleLt α hα))⟩
  let γ : ℕ → {α : Ordinal.{0} // α < Θ.ord} := fun k =>
    (step^[k]) ⟨Order.succ γ₀, hΘlim.succ_lt hγ₀lt⟩
  let δ : Ordinal.{0} := ⨆ k : ℕ, (γ k).1
  have hδlt : δ < Θ.ord :=
    Ordinal.iSup_lt_of_lt_cof (by rwa [hΘreg.cof_ord]) fun k => (γ k).2
  have hγ₀δ : γ₀ < δ :=
    lt_of_lt_of_le (Order.lt_succ_of_not_isMax (not_isMax_iff.2 ⟨Θ.ord, hγ₀lt⟩))
      (le_ciSup (Ordinal.bddAbove_of_small) 0)
  have htUnb : Unb (χ δ) := hunb_of_gt δ hγ₀δ hδlt
  let ξ : ℕ → Ordinal.{0} := fun k => sample (γ k).1 (γ k).2 (χ δ)
  have hξspec : ∀ k, (γ k).1 < ξ k ∧ ξ k < (γ (k + 1)).1 ∧ χ (ξ k) = χ δ := fun k => by
    have hsp : (γ k).1 < ξ k ∧ ξ k < Θ.ord ∧ χ (ξ k) = χ δ := by
      dsimp only [ξ, sample]; rw [dif_pos htUnb]; exact (htUnb (γ k).1 (γ k).2).choose_spec
    have hsup : ξ k ≤ ⨆ t : Set ℕ, sample (γ k).1 (γ k).2 t :=
      le_ciSup (Ordinal.bddAbove_of_small) (χ δ)
    have hsupLt : ⨆ t : Set ℕ, sample (γ k).1 (γ k).2 t < Θ.ord :=
      Ordinal.iSup_lt_of_lt_cof (by rwa [hΘreg.cof_ord]) (hsampleLt (γ k).1 (γ k).2)
    have hlt1 : ξ k < (γ (k + 1)).1 := by
      simp only [γ, Function.iterate_succ', Function.comp_apply, step]
      exact lt_of_le_of_lt hsup (Order.lt_succ_of_not_isMax (not_isMax_iff.2 ⟨Θ.ord, hsupLt⟩))
    exact ⟨hsp.1, hlt1, hsp.2.2⟩
  have hξmono : StrictMono ξ := strictMono_nat_of_lt_succ fun k =>
    lt_trans (hξspec k).2.1 (hξspec (k + 1)).1
  have hξsup : (⨆ k, ξ k) = δ := le_antisymm
    (ciSup_le fun k => le_trans (hξspec k).2.1.le
      (le_ciSup (Ordinal.bddAbove_of_small) (k + 1)))
    (ciSup_le fun k => le_trans (hξspec k).1.le
      (le_ciSup (Ordinal.bddAbove_of_small) k))
  exact ⟨ξ, hξmono, fun k => by rw [hξsup]; exact (hξspec k).2.2⟩

private theorem exists_reflCard (n : ℕ) : ∃ μ : Cardinal.{0}, ReflCardProp n μ.out := by
  have hinf : ∀ o : Ordinal.{0}, Infinite (muCard o).out := fun o =>
    Cardinal.infinite_iff.2 (by rw [Cardinal.mk_out]; exact aleph0_le_muCard o)
  let P (o : Ordinal.{0}) : PData (muCard o).out :=
    let _ := hinf o; mkPairingData (muCard o).out
  obtain ⟨ξ, hξmono, hξcol⟩ :=
    exists_monochromatic_omega_sup (fun o => pthSet (n + 1) (P o))
  let δ := ⨆ j, ξ j
  refine ⟨muCard δ, P δ, fun k => muCard (ξ k), fun k => P (ξ k),
    fun k => aleph0_le_muCard (ξ k),
    fun _ _ h => muCard_strictMono (hξmono h),
    fun k => muCard_pow_aleph0 (ξ k),
    by rw [Cardinal.mk_out, muCard_omega_sup hξmono],
    hξcol⟩

private theorem exists_minimal_refl_witness (n : ℕ) :
    ∃ (μ : Cardinal.{0}) (κ : ℕ → Cardinal.{0}),
      (∀ m, Cardinal.aleph0 ≤ κ m) ∧
      StrictMono κ ∧
      (∀ m, κ m ^ Cardinal.aleph0 = κ m) ∧
      (⨆ m, κ m) ^ Cardinal.aleph0 = μ ∧
      ReflCardProp n μ.out ∧
      (∀ m, ¬ ReflCardProp n (κ m).out) ∧
      (∀ m (φ : SOSentence FirstOrder.Language.empty), φ.IsGenSigma1 (n + 1) →
        (@SOSentence.Realize FirstOrder.Language.empty (κ m).out (emptyStruct _) φ ↔
          @SOSentence.Realize FirstOrder.Language.empty μ.out (emptyStruct _) φ)) := by
  let S : Set Cardinal.{0} := {c | ReflCardProp n c.out}
  let μ : Cardinal.{0} := sInf S
  have hμ : μ ∈ S := csInf_mem (exists_reflCard n)
  obtain ⟨PM, κ, PD, hinf, hmono, hpow, hcard, hpth⟩ := hμ
  rw [Cardinal.mk_out] at hcard
  have hlt : ∀ m, κ m < μ := fun m =>
    lt_of_lt_of_le (hmono (Nat.lt_succ_self m))
      (le_trans (le_ciSup (Cardinal.bddAbove_of_small) (m + 1))
        (by rw [hcard]; exact Cardinal.self_le_power _ Cardinal.one_le_aleph0))
  have hnot : ∀ m, ¬ ReflCardProp n (κ m).out := fun m hm =>
    not_lt_of_ge (csInf_le' (s := S) hm) (hlt m)
  have hμInf : Infinite μ.out := Cardinal.infinite_iff.2 (by
    rw [Cardinal.mk_out]; exact le_trans (hinf 0) (hlt 0).le)
  have hκInf : ∀ m, Infinite (κ m).out := fun m =>
    Cardinal.infinite_iff.2 (by rw [Cardinal.mk_out]; exact hinf m)
  exact ⟨μ, κ, hinf, hmono, hpow, hcard.symm,
    ⟨PM, κ, PD, hinf, hmono, hpow, by rw [Cardinal.mk_out, hcard], hpth⟩,
    hnot, fun m φ hφ => by
      let _ := hκInf m; let _ := hμInf
      exact genSigma1_iff_of_pthSet_eq (PD m) PM (hpth m) φ hφ⟩

/-! ### Exact Ultraproduct Cardinality Dichotomy -/

private theorem ultraproduct_card_of_const_mem {A : ℕ → Type} [∀ i, Nonempty (A i)]
    {u : Ultrafilter ℕ} {s : Set ℕ} (hs : s ∈ u) {κ : Cardinal.{0}}
    (hcard : ∀ i ∈ s, Cardinal.mk (A i) = κ) (hpow : κ ^ Cardinal.aleph0 = κ) :
    Cardinal.mk ((u : Filter ℕ).Product A) = κ := by
  have he : ∀ i : ℕ, i ∈ s → Nonempty (A i ≃ κ.out) := fun i hi =>
    Cardinal.eq.1 ((hcard i hi).trans (Cardinal.mk_out κ).symm)
  obtain ⟨i₀, hi₀⟩ := Filter.nonempty_of_mem hs
  have hκne : Nonempty κ.out := ⟨(Classical.choice (he i₀ hi₀)) (Classical.arbitrary (A i₀))⟩
  let _ := hκne
  classical
  let toOut (i : ℕ) : A i → κ.out := fun x =>
    if hi : i ∈ s then (Classical.choice (he i hi)) x else Classical.arbitrary κ.out
  let fromOut (i : ℕ) : κ.out → A i := fun y =>
    if hi : i ∈ s then (Classical.choice (he i hi)).symm y else Classical.arbitrary (A i)
  have hlow : κ ≤ Cardinal.mk ((u : Filter ℕ).Product A) := by
    rw [← Cardinal.mk_out κ]
    refine Cardinal.mk_le_of_injective (f := fun y : κ.out =>
      ((fun i => fromOut i y) : (u : Filter ℕ).Product A)) fun y₁ y₂ h => ?_
    have heq : {i : ℕ | fromOut i y₁ = fromOut i y₂} ∈ u := Quotient.exact h
    obtain ⟨i, his, hfi⟩ := Filter.nonempty_of_mem (Filter.inter_mem hs heq)
    change (if hi : i ∈ s then (Classical.choice (he i hi)).symm y₁ else _) =
      (if hi : i ∈ s then (Classical.choice (he i hi)).symm y₂ else _) at hfi
    rw [dif_pos his, dif_pos his] at hfi
    exact (Classical.choice (he i his)).symm.injective hfi
  have hupp : Cardinal.mk ((u : Filter ℕ).Product A) ≤ κ := by
    have hle' : Cardinal.mk ((u : Filter ℕ).Product A) ≤ Cardinal.mk (ℕ → κ.out) :=
      Cardinal.mk_le_of_injective
        (f := fun q : (u : Filter ℕ).Product A => fun i => toOut i (Quotient.out q i))
        fun q₁ q₂ h => by
          have hev : ∀ᶠ i in (u : Filter ℕ), Quotient.out q₁ i = Quotient.out q₂ i :=
            Filter.mem_of_superset hs fun i his => by
              have hi := congrFun h i
              simp only [toOut, dif_pos his] at hi
              exact (Classical.choice (he i his)).injective hi
          rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
          exact Quotient.sound hev
    simp only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_out, Cardinal.lift_id, hpow] at hle'
    exact hle'
  exact le_antisymm hupp hlow

private theorem ultraproduct_card_of_unbounded {κ : ℕ → Cardinal.{0}}
    (hinf : ∀ m, Cardinal.aleph0 ≤ κ m) (hmono : StrictMono κ) (idxOf : ℕ → ℕ)
    {u : Ultrafilter ℕ} (hunb : ∀ m : ℕ, {i : ℕ | m ≤ idxOf i} ∈ u) :
    Cardinal.mk ((u : Filter ℕ).Product (fun i => (κ (idxOf i)).out)) =
      (⨆ m, κ m) ^ Cardinal.aleph0 := by
  let A (i : ℕ) : Type := (κ (idxOf i)).out
  let lam : Cardinal.{0} := ⨆ m, κ m
  have hbdd : BddAbove (Set.range κ) := Cardinal.bddAbove_of_small
  have hleLam : ∀ m, κ m ≤ lam := le_ciSup hbdd
  have hne : ∀ i, Nonempty (A i) := fun i => by
    have _ : Infinite (A i) := Cardinal.infinite_iff.2 (by rw [Cardinal.mk_out]; exact hinf _)
    exact inferInstance
  have hupp : Cardinal.mk ((u : Filter ℕ).Product A) ≤ lam ^ Cardinal.aleph0 := by
    have h1 : Cardinal.mk ((u : Filter ℕ).Product A) ≤ Cardinal.mk (∀ i, A i) :=
      Cardinal.mk_le_of_injective (f := Quotient.out) Quotient.out_injective
    have h2 : Cardinal.mk (∀ i, A i) ≤ lam ^ Cardinal.aleph0 := by
      rw [Cardinal.mk_pi]
      have hp := Cardinal.prod_le_prod (fun i => Cardinal.mk (A i)) (fun _ => lam) fun i => by
        rw [Cardinal.mk_out]; exact hleLam (idxOf i)
      simpa only [Cardinal.prod_const', Cardinal.mk_nat] using hp
    exact le_trans h1 h2
  have hlow : lam ^ Cardinal.aleph0 ≤ Cardinal.mk ((u : Filter ℕ).Product A) := by
    let L : Type := lam.out
    have hLcard : Cardinal.mk L = lam := Cardinal.mk_out lam
    obtain ⟨rL, hwoL, hrL⟩ := Cardinal.exists_ord_eq L
    let _ := hwoL
    have hrLam : Ordinal.type rL = lam.ord := hrL.symm.trans (congrArg Cardinal.ord hLcard)
    let Em (m : ℕ) : Type := Option {x : L | Ordinal.typein rL x < (κ m).ord}
    have hpack : ∀ m : ℕ, ∃ f : (Fin (m + 1) → Em m) → (κ m).out, Function.Injective f :=
      fun m => by
        have hEm : Cardinal.mk (Em m) = κ m := by
          have hc : Cardinal.mk {x : L | Ordinal.typein rL x < (κ m).ord} = κ m :=
            card_typein_lt_ord rL hrL.symm (hLcard.symm ▸ hleLam m)
          rw [Cardinal.mk_option, hc, Cardinal.add_one_of_aleph0_le (hinf m)]
        have htup : Cardinal.mk (Fin (m + 1) → Em m) ≤ Cardinal.mk (κ m).out := by
          rw [Cardinal.mk_arrow, Cardinal.mk_fintype (Fin (m + 1)), Fintype.card_fin]
          simp only [Cardinal.lift_id, hEm, Cardinal.mk_out]
          exact Cardinal.power_nat_le (hinf m)
        obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 htup
        exact ⟨emb, emb.injective⟩
    choose pack hpackInj using hpack
    classical
    let phi : (ℕ → L) → (u : Filter ℕ).Product A := fun f =>
      ((fun i : ℕ =>
        pack (idxOf i) fun r : Fin (idxOf i + 1) =>
          if hr : Ordinal.typein rL (f r.1) < (κ (idxOf i)).ord then some ⟨f r.1, hr⟩
          else none) : (u : Filter ℕ).Product A)
    have hltExists : ∀ x : L, ∃ m : ℕ, Ordinal.typein rL x < (κ m).ord := fun x => by
      have hc : (Ordinal.typein rL x).card < lam :=
        Cardinal.lt_ord.1 (hrLam ▸ Ordinal.typein_lt_type rL x)
      by_contra hno
      exact not_le_of_gt hc (ciSup_le fun m =>
        le_of_not_gt fun hlt => hno ⟨m, Cardinal.lt_ord.2 hlt⟩)
    have hphiInj : Function.Injective phi := fun f₁ f₂ heq => by
      by_contra hneF
      have ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, f₁ r₀ ≠ f₂ r₀ :=
        Classical.byContradiction fun h => hneF (funext fun r =>
          Classical.byContradiction fun hr => h ⟨r, hr⟩)
      obtain ⟨m₁, hm₁⟩ := hltExists (f₁ r₀)
      obtain ⟨m₂, hm₂⟩ := hltExists (f₂ r₀)
      let m₀ : ℕ := max r₀ (max m₁ m₂)
      have hev : {i : ℕ | pack (idxOf i) _ = pack (idxOf i) _} ∈ u := Quotient.exact heq
      obtain ⟨i, him, hpi⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hunb m₀) hev)
      have hm₀ : m₀ ≤ idxOf i := him
      have hrlt : r₀ < idxOf i + 1 := by omega
      have h1 : Ordinal.typein rL (f₁ r₀) < (κ (idxOf i)).ord :=
        lt_of_lt_of_le hm₁ (Cardinal.ord_le_ord.2 (hmono.monotone (by omega)))
      have h2 : Ordinal.typein rL (f₂ r₀) < (κ (idxOf i)).ord :=
        lt_of_lt_of_le hm₂ (Cardinal.ord_le_ord.2 (hmono.monotone (by omega)))
      have hval := congrFun (hpackInj (idxOf i) hpi) ⟨r₀, hrlt⟩
      change (if hr : Ordinal.typein rL (f₁ r₀) < (κ (idxOf i)).ord then some (⟨f₁ r₀,
        hr⟩ : {x : L | Ordinal.typein rL x < (κ (idxOf i)).ord})
          else none) =
        (if hr : Ordinal.typein rL (f₂ r₀) < (κ (idxOf i)).ord then some (⟨f₂ r₀,
          hr⟩ : {x : L | Ordinal.typein rL x < (κ (idxOf i)).ord})
          else none) at hval
      rw [dif_pos h1, dif_pos h2] at hval
      exact hr₀ (congrArg Subtype.val (Option.some.inj hval))
    have hle := Cardinal.mk_le_of_injective hphiInj
    simpa only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id, hLcard] using hle
  exact le_antisymm hupp hlow

private theorem unbounded_cFst_of_avoiding {u : Ultrafilter ℕ}
    (hav : ∀ m : ℕ, cFiber m ∉ u) (m₀ : ℕ) : {i : ℕ | m₀ ≤ cFst i} ∈ u := by
  induction m₀ with
  | zero => exact Filter.mem_of_superset Filter.univ_mem fun _ _ => Nat.zero_le _
  | succ m ih =>
    have hnm : (cFiber m)ᶜ ∈ u := Ultrafilter.compl_mem_iff_notMem.2 (hav m)
    refine Filter.mem_of_superset (Filter.inter_mem ih hnm) fun i ⟨hge, hne⟩ => ?_
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hge (Ne.symm hne))

private theorem up_fin_of_const {A : ℕ → Type} [∀ i, Nonempty (A i)]
    {u : Ultrafilter ℕ} {s : Set ℕ} (hs : s ∈ u) {k : ℕ}
    (hk : ∀ i ∈ s, Nonempty (A i ≃ Fin (k + 1))) :
    Finite ((u : Filter ℕ).Product A) := by
  classical
  let f (j : Fin (k + 1)) : (u : Filter ℕ).Product A :=
    ((fun i => if hi : i ∈ s then (Classical.choice (hk i hi)).symm j
      else Classical.arbitrary (A i)) : (u : Filter ℕ).Product A)
  have hsurj : Function.Surjective f := fun q => by
    refine Quotient.inductionOn q fun g => ?_
    let part (j : Fin (k + 1)) : Set ℕ :=
      {i | ∃ hi : i ∈ s, Classical.choice (hk i hi) (g i) = j}
    have hcov : s ⊆ ⋃ j ∈ (Set.univ : Set (Fin (k + 1))), part j :=
      fun i hi => Set.mem_iUnion.2 ⟨Classical.choice (hk i hi) (g i),
        Set.mem_iUnion.2 ⟨trivial, ⟨hi, rfl⟩⟩⟩
    obtain ⟨j, _, hj⟩ := (ultrafilter_biUnion_mem_iff u Set.finite_univ part).1
      (Filter.mem_of_superset hs hcov)
    refine ⟨j, Quotient.sound (Filter.mem_of_superset hj fun i ⟨hi, hgi⟩ => ?_)⟩
    change (if hi : i ∈ s then (Classical.choice (hk i hi)).symm j else _) = g i
    rw [dif_pos hi, ← hgi, Equiv.symm_apply_apply]
  exact Finite.of_surjective f hsurj

private theorem ultraproduct_infinite_of_unbounded_fin (idxOf : ℕ → ℕ) {u : Ultrafilter ℕ}
    (hunb : ∀ m : ℕ, {i : ℕ | m ≤ idxOf i} ∈ u) :
    Infinite ((u : Filter ℕ).Product (fun i => Fin (idxOf i + 1))) := by
  let g (k : ℕ) : (u : Filter ℕ).Product (fun i => Fin (idxOf i + 1)) :=
    ((fun i : ℕ => if h : k ≤ idxOf i then (⟨k, Nat.lt_succ_of_le h⟩ : Fin (idxOf i + 1)) else 0) :
      (u : Filter ℕ).Product (fun i => Fin (idxOf i + 1)))
  refine Infinite.of_injective g fun k₁ k₂ heq => ?_
  have hev : {i : ℕ | _} ∈ u := Quotient.exact heq
  obtain ⟨i, him, hgi⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hunb (max k₁ k₂)) hev)
  have h1 : k₁ ≤ idxOf i := le_trans (Nat.le_max_left k₁ k₂) him
  have h2 : k₂ ≤ idxOf i := le_trans (Nat.le_max_right k₁ k₂) him
  change (if h : k₁ ≤ idxOf i then (⟨k₁, Nat.lt_succ_of_le h⟩ : Fin (idxOf i + 1)) else 0) =
    (if h : k₂ ≤ idxOf i then (⟨k₂, Nat.lt_succ_of_le h⟩ : Fin (idxOf i + 1)) else 0) at hgi
  rw [dif_pos h1, dif_pos h2] at hgi
  exact congrArg Fin.val hgi

/-- **Main Theorem (Uniform Simultaneous Separation across All Languages and Levels)**:
For every first-order language `L` and every `n : ℕ`, there exists a single countable sequence
`B : ℕ → Type` of nonempty `L`-structures such that:
1. every sentence `φ` in `IsBoolGenSigma1 n` (in particular every strict prenex `Σ^1_n` sentence,
   every strict prenex `Π^1_n` sentence, and every Boolean combination of generalized `Σ^1_n`
   sentences with interleaved first-order quantifiers and arbitrary relation arities) is L-clopen
   on both `βℕ` (`Ultrafilter ℕ`) and `βℕ \ ℕ` (`NonprincipalUltrafilter`);
2. there exists a strict prenex positive-arity pure-equality `Σ^1_{n+1}` sentence `ψ` whose truth
   set is closed and non-open (hence neither L-clopen on `βℕ` nor L-clopen on `βℕ \ ℕ`);
3. there exists a strict prenex positive-arity pure-equality `Π^1_{n+1}` sentence `χ` (semantically
   negating `ψ`) whose truth set is open and non-closed (hence neither L-clopen on `βℕ` nor
   L-clopen on `βℕ \ ℕ`). -/
theorem mathoverflow_496557_simultaneous_every_language
    (L : FirstOrder.Language.{u, v}) (n : ℕ) :
    ∃ (B : ℕ → Type) (_ : ∀ i, L.Structure (B i)) (_ : ∀ i, Nonempty (B i)),
      (∀ φ : SOSentence L, IsBoolGenSigma1 n φ →
        IsLClopen B φ ∧ IsLClopenNonprincipal B φ) ∧
      (∃ ψ : SOSentence L, ψ.IsSigma1 (n + 1) ∧ ψ.HasPosArities ∧ ψ.IsPureEquality ∧
        IsClosed (UltraproductTruthSet B ψ) ∧ ¬ IsOpen (UltraproductTruthSet B ψ) ∧
        ¬ IsLClopen B ψ ∧
        IsClosed (NonprincipalTruthSet B ψ) ∧ ¬ IsOpen (NonprincipalTruthSet B ψ) ∧
        ¬ IsLClopenNonprincipal B ψ) ∧
      (∃ χ : SOSentence L, χ.IsPi1 (n + 1) ∧ χ.HasPosArities ∧ χ.IsPureEquality ∧
        IsOpen (UltraproductTruthSet B χ) ∧ ¬ IsClosed (UltraproductTruthSet B χ) ∧
        ¬ IsLClopen B χ ∧
        IsOpen (NonprincipalTruthSet B χ) ∧ ¬ IsClosed (NonprincipalTruthSet B χ) ∧
        ¬ IsLClopenNonprincipal B χ) := by
  cases n with
  | zero =>
    let B (i : ℕ) : Type := Fin (cFst i + 1)
    let inst (i : ℕ) : L.Structure (B i) := ptStruct L (B i) 0
    have hne : ∀ i, Nonempty (B i) := fun _ => ⟨0⟩
    let ψ : SOSentence L := phiInf L
    let χ : SOSentence L := toPrenex L false [[2]] dedekindInfMat.neg
    have htr : UltraproductTruthSet B ψ = {u : Ultrafilter ℕ | ∀ m : ℕ, cFiber m ∉ u} := by
      ext u
      change ψ.Realize ((u : Filter ℕ).Product B) ↔ ∀ m, cFiber m ∉ u
      rw [phiInf_realize]
      refine ⟨fun hinf m hm => ?_, fun hav =>
        ultraproduct_infinite_of_unbounded_fin cFst (unbounded_cFst_of_avoiding hav)⟩
      have hfin : Finite ((u : Filter ℕ).Product B) :=
        up_fin_of_const hm fun i (hi : cFst i = m) =>
          ⟨Equiv.cast (congrArg (fun t => Fin (t + 1)) hi)⟩
      exact not_finite ((u : Filter ℕ).Product B)
    have hntr : NonprincipalTruthSet B ψ =
        {u : NonprincipalUltrafilter | ∀ m : ℕ, cFiber m ∉ u.1} :=
      Set.ext fun u => Set.ext_iff.1 htr u.1
    have hχneg : ∀ u : Ultrafilter ℕ,
        χ.Realize ((u : Filter ℕ).Product B) ↔ ¬ ψ.Realize ((u : Filter ℕ).Product B) := fun u => by
      dsimp only [χ, ψ, phiInf]; rw [toPrenexSentence_realize, toPrenexSentence_realize]
      let P := (u : Filter ℕ).Product B
      have d₀ : P := Classical.arbitrary P
      have hc : dedekindInfMat.AllVarsIn [] := by
        have f2 : ∀ {a b : ℕ} {l : List ℕ}, a ∈ l → b ∈ l →
            ∀ k : Fin 2, (![a, b] : Fin 2 → ℕ) k ∈ l :=
          fun ha hb k => Fin.cases ha (fun j => Fin.cases hb (fun l => Fin.elim0 l) j) k
        have a0 : (0 : ℕ) ∈ ([1, 0] : List ℕ) := List.mem_cons_of_mem 1 (List.mem_singleton.2 rfl)
        have a1 : (1 : ℕ) ∈ ([1, 0] : List ℕ) := List.mem_cons_self
        have b0 : (0 : ℕ) ∈ ([2, 1, 0] : List ℕ) := List.mem_cons_of_mem 2 a0
        have b1 : (1 : ℕ) ∈ ([2, 1, 0] : List ℕ) := List.mem_cons_of_mem 2 a1
        have b2 : (2 : ℕ) ∈ ([2, 1, 0] : List ℕ) := List.mem_cons_self
        have c0 : (0 : ℕ) ∈ ([0, 1] : List ℕ) := List.mem_cons_self
        have c1 : (1 : ℕ) ∈ ([0, 1] : List ℕ) := List.mem_cons_of_mem 0 (List.mem_singleton.2 rfl)
        have hc1 : NFO.AllVarsIn [] (NFO.all 0 (NFO.ex 1
            (((CtxProj.ofBHead.{0} [2] [] []).atom ⟨0, Nat.zero_lt_one⟩ ![0, 1]).conj
              (NFO.all 2 (((CtxProj.ofBHead.{0} [2] [] []).atom
                ⟨0, Nat.zero_lt_one⟩ ![0, 2]).imp (.eq 2 1)))))) :=
          ⟨⟨⟨⟨f2 a0 a1, ⟨f2 b0 b2, b2, b1⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩
        have hc2 : NFO.AllVarsIn [] (NFO.all 0 (NFO.all 1 (NFO.all 2
            ((((CtxProj.ofBHead.{0} [2] [] []).atom ⟨0, Nat.zero_lt_one⟩ ![0, 2]).conj
              ((CtxProj.ofBHead.{0} [2] [] []).atom ⟨0, Nat.zero_lt_one⟩ ![1, 2])).imp
              (.eq 0 1))))) :=
          ⟨⟨⟨f2 b0 b2, f2 b1 b2, trivial⟩, trivial⟩, b0, b1⟩
        have hc3 : NFO.AllVarsIn [] (NFO.ex 1 (NFO.all 0
            (((CtxProj.ofBHead.{0} [2] [] []).atom ⟨0, Nat.zero_lt_one⟩ ![0, 1]).neg))) :=
          ⟨⟨⟨f2 c0 c1, trivial⟩, trivial⟩, trivial⟩
        exact ⟨⟨hc1, ⟨⟨hc2, hc3, trivial⟩, trivial⟩, trivial⟩, trivial⟩
      refine (evalBlocks_congr false [[2]] fun B => ?_).trans (evalBlocks_neg true [[2]] _)
      exact ⟨fun h hall => h d₀ (hall d₀),
        fun hn d hs => hn fun d' => (allVars_congr _ dedekindInfMat [] hc _ _
          (fun _ h => False.elim (List.not_mem_nil h))).1 hs⟩
    have htrC : UltraproductTruthSet B χ = (UltraproductTruthSet B ψ)ᶜ :=
      Set.ext hχneg
    have hntrC : NonprincipalTruthSet B χ = (NonprincipalTruthSet B ψ)ᶜ :=
      Set.ext fun u => hχneg u.1
    refine ⟨B, inst, hne, ?_, ?_, ?_⟩
    · intro φ hφ
      have hcl : IsLClopen B φ := isLClopen_boolClosure B
        (fun θ hθ => (firstOrder_isLClopen B θ (show θ.IsSigma1 0 by exact hθ)).2.1) hφ
      exact ⟨hcl, isLClopen_imp_nonprincipal B hcl⟩
    · obtain ⟨hs, hp, he⟩ := phiInf_meta L
      refine ⟨ψ, hs, hp, he, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htr]; exact cFiber_avoiding_isClosed
      · rw [htr]; exact cFiber_avoiding_not_isOpen
      · rw [IsLClopen, htr]; exact cFiber_avoiding_not_isClopen
      · rw [hntr]; exact cFiber_avoiding_nonprincipal_isClosed
      · rw [hntr]; exact cFiber_avoiding_nonprincipal_not_isOpen
      · rw [IsLClopenNonprincipal, hntr]; exact cFiber_avoiding_nonprincipal_not_isClopen
    · obtain ⟨hpi, hp, he⟩ := toPrenexSentence_isPi1 L [[2]]
        (by intro bs hbs r hr; cases List.mem_singleton.1 hbs
            cases List.mem_singleton.1 hr; omega) dedekindInfMat.neg
      refine ⟨χ, hpi, hp, he, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htrC, isOpen_compl_iff, htr]; exact cFiber_avoiding_isClosed
      · rw [htrC, isClosed_compl_iff, htr]; exact cFiber_avoiding_not_isOpen
      · rw [IsLClopen, htrC, isClopen_compl_iff, htr]; exact cFiber_avoiding_not_isClopen
      · rw [hntrC, isOpen_compl_iff, hntr]; exact cFiber_avoiding_nonprincipal_isClosed
      · rw [hntrC, isClosed_compl_iff, hntr]; exact cFiber_avoiding_nonprincipal_not_isOpen
      · rw [IsLClopenNonprincipal, hntrC, isClopen_compl_iff, hntr]
        exact cFiber_avoiding_nonprincipal_not_isClopen
  | succ n =>
    obtain ⟨μ, κ, hinf, hmono, hpow, hsup, hμRefl, hκNot, hth⟩ := exists_minimal_refl_witness n
    obtain ⟨blocks, hlen, hpos, mat, hmat⟩ := exists_psiBlocks n
    let B (i : ℕ) : Type := (κ (cFst i)).out
    have hne : ∀ i, Nonempty (B i) := fun i => by
      have _ : Infinite (B i) := Cardinal.infinite_iff.2 (by rw [Cardinal.mk_out]; exact hinf _)
      exact inferInstance
    let b₀ (i : ℕ) : B i := Classical.choice (hne i)
    let inst (i : ℕ) : L.Structure (B i) := ptStruct L (B i) (b₀ i)
    have hμne : Nonempty μ.out := by
      have _ : Infinite μ.out := Cardinal.infinite_iff.2 (by
        rw [Cardinal.mk_out, ← hsup]
        exact le_trans (hinf 0) (le_trans (le_ciSup (Cardinal.bddAbove_of_small) 0)
          (Cardinal.self_le_power _ Cardinal.one_le_aleph0)))
      exact inferInstance
    let m₀ : μ.out := Classical.choice hμne
    have hdich : ∀ u : Ultrafilter ℕ,
        (∀ m, cFiber m ∉ u → True) ∧
        ((∃ m, cFiber m ∈ u ∧ Nonempty (((u : Filter ℕ).Product B) ≃ (κ m).out)) ∨
          ((∀ m, cFiber m ∉ u) ∧ Nonempty (((u : Filter ℕ).Product B) ≃ μ.out))) := fun u => by
      refine ⟨fun _ _ => trivial, ?_⟩
      by_cases hex : ∃ m, cFiber m ∈ u
      · obtain ⟨m, hm⟩ := hex
        have hc : Cardinal.mk ((u : Filter ℕ).Product B) = Cardinal.mk (κ m).out := by
          rw [Cardinal.mk_out]
          exact ultraproduct_card_of_const_mem hm
            (fun i (hi : cFst i = m) => by
              change Cardinal.mk (κ (cFst i)).out = _; rw [hi, Cardinal.mk_out])
            (hpow m)
        exact Or.inl ⟨m, hm, Cardinal.eq.1 hc⟩
      · have hav : ∀ m, cFiber m ∉ u := fun m hm => hex ⟨m, hm⟩
        have hc : Cardinal.mk ((u : Filter ℕ).Product B) = Cardinal.mk μ.out := by
          rw [Cardinal.mk_out, ← hsup]
          exact ultraproduct_card_of_unbounded hinf hmono cFst (unbounded_cFst_of_avoiding hav)
        exact Or.inr ⟨hav, Cardinal.eq.1 hc⟩
    let matC : NFO (bCtx blocks []) := closeNFO mat
    let ψ : SOSentence L := toPrenex L true blocks matC
    let χ : SOSentence L := toPrenex L false blocks matC.neg
    have hmatC_indep : ∀ (X : Type) (B' : BlocksEnv X blocks) (d₁ d₂ : X),
        matC.eval (flatBEnv blocks B' (empEnv X)) (fun _ => d₁) ↔
          matC.eval (flatBEnv blocks B' (empEnv X)) (fun _ => d₂) := fun X B' d₁ d₂ =>
      allVars_congr _ matC [] (closeNFO_allVarsIn mat) _ _
        fun _ h => False.elim (List.not_mem_nil h)
    have hmatC_eq : ∀ (X : Type) (B' : BlocksEnv X blocks) (d : X),
        matC.eval (flatBEnv blocks B' (empEnv X)) (fun _ => d) ↔
          ∀ a : X, mat.eval (flatBEnv blocks B' (empEnv X)) (fun _ => a) :=
      fun X B' d => forall_congr' fun a => by
        let E := flatBEnv blocks B' (empEnv X)
        refine (eval_fixFreeToZero [0] E mat.protectZero mat.protectZero_noBindZero _).trans
          ((NFO.eval_protectZero E mat _).trans ?_)
        have hv : (fun x : ℕ =>
            if x = 0 then
              (if (0 : ℕ) ∈ ([0] : List ℕ) then Function.update (fun _ => d) 0 a 0
               else Function.update (fun _ => d) 0 a 0)
            else
              (if x + 1 ∈ ([0] : List ℕ) then Function.update (fun _ => d) 0 a (x + 1)
               else Function.update (fun _ => d) 0 a 0)) = fun _ => a := funext fun x => by
          by_cases hx : x = 0
          · simp only [hx, ↓reduceIte, ite_self, Function.update_self]
          · have hne : x + 1 ∉ ([0] : List ℕ) := fun h =>
              Nat.succ_ne_zero x (List.mem_singleton.1 h)
            simp only [hx, hne, ↓reduceIte, Function.update_self]
        rw [hv]
    have hψreal : ∀ (X : Type) [L.Structure X] [Nonempty X],
        ψ.Realize X ↔ ReflCardProp n X := fun X _ _ => by
      have d₀ : X := Classical.arbitrary X
      refine (toPrenexSentence_realize true blocks matC).trans
        ((evalBlocks_congr true blocks fun B' =>
          ⟨fun h => (hmatC_eq X B' d₀).1 (h d₀),
            fun h d => (hmatC_eq X B' d).2 h⟩).trans (hmat X))
    have hχreal : ∀ (X : Type) [L.Structure X] [Nonempty X],
        χ.Realize X ↔ ¬ ψ.Realize X := fun X _ _ => by
      have d₀ : X := Classical.arbitrary X
      refine (toPrenexSentence_realize false blocks matC.neg).trans
        ((evalBlocks_congr false blocks fun B' =>
          ⟨fun h hall => h d₀ (hall d₀),
            fun hn d hs => hn fun d' => (hmatC_indep X B' d d').1 hs⟩).trans
          ((evalBlocks_neg true blocks _).trans
            (toPrenexSentence_realize true blocks matC).not.symm))
    have htr : UltraproductTruthSet B ψ = {u : Ultrafilter ℕ | ∀ m : ℕ, cFiber m ∉ u} := by
      ext u
      rcases (hdich u).2 with ⟨m, hm, ⟨e⟩⟩ | ⟨hav, ⟨e⟩⟩
      · have hL := upPtEqv L B b₀ u
          (Classical.choice (show Nonempty (κ m).out from ⟨e (Classical.arbitrary _)⟩)) e
        have hiff : ψ.Realize ((u : Filter ℕ).Product B) ↔ ReflCardProp n (κ m).out :=
          (@sent_realize_eqv L _ _ _
            (ptStruct L (κ m).out _) hL ψ).symm.trans
            (@hψreal (κ m).out (ptStruct L _ _) ⟨e (Classical.arbitrary _)⟩)
        exact ⟨fun h => False.elim (hκNot m (hiff.1 h)), fun hall => False.elim (hall m hm)⟩
      · have hL := upPtEqv L B b₀ u m₀ e
        have hiff : ψ.Realize ((u : Filter ℕ).Product B) ↔ ReflCardProp n μ.out :=
          (@sent_realize_eqv L _ _ _ (ptStruct L μ.out m₀) hL ψ).symm.trans
            (@hψreal μ.out (ptStruct L μ.out m₀) hμne)
        exact ⟨fun _ => hav, fun _ => hiff.2 hμRefl⟩
    have hntr : NonprincipalTruthSet B ψ =
        {u : NonprincipalUltrafilter | ∀ m : ℕ, cFiber m ∉ u.1} :=
      Set.ext fun u => Set.ext_iff.1 htr u.1
    have htrC : UltraproductTruthSet B χ = (UltraproductTruthSet B ψ)ᶜ :=
      Set.ext fun u => hχreal ((u : Filter ℕ).Product B)
    have hntrC : NonprincipalTruthSet B χ = (NonprincipalTruthSet B ψ)ᶜ :=
      Set.ext fun u => hχreal ((u.1 : Filter ℕ).Product B)
    refine ⟨B, inst, hne, ?_, ?_, ?_⟩
    · intro φ hφ
      have hcl : IsLClopen B φ := isLClopen_of_const B
        (P := @SOSentence.Realize L μ.out (ptStruct L μ.out m₀) φ) fun u => by
          rcases (hdich u).2 with ⟨m, _, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
          · let km₀ : (κ m).out := e (Classical.arbitrary _)
            have hL := upPtEqv L B b₀ u km₀ e
            exact (@sent_realize_eqv L _ _ _ (ptStruct L _ km₀) hL φ).symm.trans
              (ptBoolTransfer L (Nat.succ_pos n) km₀ m₀ (hth m) hφ)
          · have hL := upPtEqv L B b₀ u m₀ e
            exact (@sent_realize_eqv L _ _ _ (ptStruct L _ m₀) hL φ).symm
      exact ⟨hcl, isLClopen_imp_nonprincipal B hcl⟩
    · obtain ⟨hs, hp, he⟩ := toPrenexSentence_isSigma1 L blocks hpos matC
      rw [hlen] at hs
      exact ⟨ψ, hs, hp, he,
        htr ▸ cFiber_avoiding_isClosed, htr ▸ cFiber_avoiding_not_isOpen,
        by rw [IsLClopen, htr]; exact cFiber_avoiding_not_isClopen,
        hntr ▸ cFiber_avoiding_nonprincipal_isClosed,
        hntr ▸ cFiber_avoiding_nonprincipal_not_isOpen,
        by rw [IsLClopenNonprincipal, hntr]; exact cFiber_avoiding_nonprincipal_not_isClopen⟩
    · obtain ⟨hpi, hp, he⟩ := toPrenexSentence_isPi1 L blocks hpos matC.neg
      rw [hlen] at hpi
      refine ⟨χ, hpi, hp, he, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htrC, isOpen_compl_iff, htr]; exact cFiber_avoiding_isClosed
      · rw [htrC, isClosed_compl_iff, htr]; exact cFiber_avoiding_not_isOpen
      · rw [IsLClopen, htrC, isClopen_compl_iff, htr]; exact cFiber_avoiding_not_isClopen
      · rw [hntrC, isOpen_compl_iff, hntr]; exact cFiber_avoiding_nonprincipal_isClosed
      · rw [hntrC, isClosed_compl_iff, hntr]; exact cFiber_avoiding_nonprincipal_not_isOpen
      · rw [IsLClopenNonprincipal, hntrC, isClopen_compl_iff, hntr]
        exact cFiber_avoiding_nonprincipal_not_isClopen

/-- **Main Theorem 1 (Affirmative Resolution of MathOverflow #496557 on `βℕ`)**:
For every `n : ℕ`, there exist a first-order language `L` and a countable sequence `A : ℕ → Type`
of nonempty `L`-structures such that every `Σ^1_n` sentence is L-clopen with respect to `A`, while
some `Σ^1_{n+1}` sentence is not L-clopen with respect to `A`. -/
theorem mathoverflow_496557 (n : ℕ) :
    ∃ (L : FirstOrder.Language.{0, 0}) (A : ℕ → Type) (_ : ∀ i, L.Structure (A i))
      (_ : ∀ i, Nonempty (A i)),
      (∀ φ : SOSentence L, φ.IsSigma1 n → IsLClopen A φ) ∧
      (∃ ψ : SOSentence L, ψ.IsSigma1 (n + 1) ∧ ¬ IsLClopen A ψ) := by
  obtain ⟨B, inst, hne, hcl, ⟨ψ, hψs, _, _, _, _, hψn, _, _, _⟩, _⟩ :=
    mathoverflow_496557_simultaneous_every_language FirstOrder.Language.empty n
  exact ⟨FirstOrder.Language.empty, B, inst, hne,
    fun φ hφ => (hcl φ (isSigma1_imp_boolGen hφ)).1, ⟨ψ, hψs, hψn⟩⟩

/-- **Main Theorem 2 (Affirmative Resolution of MathOverflow #496557 on `βℕ \ ℕ`)**:
For every `n : ℕ`, there exist a first-order language `L` and a countable sequence `A : ℕ → Type`
of nonempty `L`-structures such that every `Σ^1_n` sentence is L-clopen on `βℕ \ ℕ` with respect
to `A`, while some `Σ^1_{n+1}` sentence is not L-clopen on `βℕ \ ℕ` with respect to `A`. -/
theorem mathoverflow_496557_nonprincipal (n : ℕ) :
    ∃ (L : FirstOrder.Language.{0, 0}) (A : ℕ → Type) (_ : ∀ i, L.Structure (A i))
      (_ : ∀ i, Nonempty (A i)),
      (∀ φ : SOSentence L, φ.IsSigma1 n → IsLClopenNonprincipal A φ) ∧
      (∃ ψ : SOSentence L, ψ.IsSigma1 (n + 1) ∧ ¬ IsLClopenNonprincipal A ψ) := by
  obtain ⟨B, inst, hne, hcl, ⟨ψ, hψs, _, _, _, _, _, _, _, hψn⟩, _⟩ :=
    mathoverflow_496557_simultaneous_every_language FirstOrder.Language.empty n
  exact ⟨FirstOrder.Language.empty, B, inst, hne,
    fun φ hφ => (hcl φ (isSigma1_imp_boolGen hφ)).2, ⟨ψ, hψs, hψn⟩⟩

private def bitCode : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, g => 2 * bitCode k (fun r => g (r + 1)) + if g 0 then 1 else 0

private theorem bitCode_lt : ∀ (k : ℕ) (g : ℕ → Bool), bitCode k g < 2 ^ k
  | 0, _ => Nat.zero_lt_one
  | k + 1, g => by
    have ih := bitCode_lt k (fun r => g (r + 1))
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    dsimp only [bitCode]; cases g 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem bitCode_inj :
    ∀ (k : ℕ) (g₁ g₂ : ℕ → Bool), bitCode k g₁ = bitCode k g₂ → ∀ r < k, g₁ r = g₂ r
  | 0, _, _, _, r, hr => False.elim (Nat.not_lt_zero r hr)
  | k + 1, g₁, g₂, heq, r, hr => by
    dsimp only [bitCode] at heq
    have h0 : g₁ 0 = g₂ 0 := by
      cases h1 : g₁ 0 <;> cases h2 : g₂ 0 <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq <;> first | rfl | omega
    have htl : bitCode k (fun t => g₁ (t + 1)) = bitCode k (fun t => g₂ (t + 1)) := by
      cases h1 : g₁ 0 <;> cases h2 : g₂ 0 <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
    cases r with
    | zero => exact h0
    | succ r => exact bitCode_inj k _ _ htl r (Nat.lt_of_succ_lt_succ hr)

private def bLen : ℕ → ℕ
  | 0 => 0
  | m + 1 => if 2 ^ (bLen m + 1) ≤ m + 2 then bLen m + 1 else bLen m

private theorem bLen_pow : ∀ i : ℕ, 2 ^ bLen i ≤ i + 1
  | 0 => le_rfl
  | m + 1 => by
    dsimp only [bLen]
    split_ifs with h
    · exact h
    · exact le_trans (bLen_pow m) (Nat.le_succ _)

private theorem bLen_mono (k : ℕ) : ∀ i : ℕ, 2 ^ k ≤ i + 1 → k ≤ bLen i
  | 0, h => by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have : 2 ≤ 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 2 (Nat.two_pow_pos k)
      omega
  | m + 1, h => by
    dsimp only [bLen]
    by_cases h1 : 2 ^ (bLen m + 1) ≤ m + 2
    · rw [if_pos h1]
      by_cases h2 : 2 ^ k ≤ m + 1
      · exact le_trans (bLen_mono k m h2) (Nat.le_succ _)
      · by_contra hgt
        have hmax : m + 1 < 2 ^ (bLen m + 1) := by
          by_contra hle'
          exact not_lt_of_ge (bLen_mono (bLen m + 1) m (by omega)) (Nat.lt_succ_self _)
        have hkp : 2 * 2 ^ (bLen m + 1) ≤ 2 ^ k := by
          calc 2 * 2 ^ (bLen m + 1) = 2 ^ (bLen m + 2) := by exact (Nat.pow_succ' (n :=
            bLen m + 1)).symm
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    · rw [if_neg h1]
      by_contra hgt
      exact h1 (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h)

theorem principal_vs_nonprincipal_all_levels (L : FirstOrder.Language.{u, v}) (n : ℕ) :
    ∃ (A : ℕ → Type) (_ : ∀ i, L.Structure (A i)) (_ : ∀ i, Nonempty (A i)),
      (∀ φ : SOSentence L, IsBoolGenSigma1 n φ → IsLClopen A φ) ∧
      (∃ ψ : SOSentence L, ψ.IsSigma1 (n + 1) ∧ ψ.HasPosArities ∧ ψ.IsPureEquality ∧
        ¬ IsLClopen A ψ) ∧
      (∀ φ : SOSentence L, IsLClopenNonprincipal A φ) := by
  cases n with
  | zero =>
    let A (i : ℕ) : Type := Fin (i + 1)
    let inst (i : ℕ) : L.Structure (A i) := ptStruct L (A i) 0
    have hne : ∀ i, Nonempty (A i) := fun _ => ⟨0⟩
    have hcardNP : ∀ u : NonprincipalUltrafilter,
        Nonempty (((u.1 : Filter ℕ).Product A) ≃ Set ℕ) := fun u => by
      have hupp : Cardinal.mk ((u.1 : Filter ℕ).Product A) ≤
          (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
        have h1 : Cardinal.mk ((u.1 : Filter ℕ).Product A) ≤ Cardinal.mk (ℕ → ℕ) :=
          Cardinal.mk_le_of_injective
            (f := fun q i => (Quotient.out q i).1)
            fun q₁ q₂ h => by
              rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
              exact Quotient.sound (Filter.Eventually.of_forall fun i =>
                Fin.ext (congrFun h i))
        have h2 : Cardinal.mk (ℕ → ℕ) ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
          simp only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id]
          refine le_trans (Cardinal.power_le_power_right
            (Cardinal.cantor Cardinal.aleph0).le) ?_
          rw [← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl]
        exact le_trans h1 h2
      have hlow : (2 : Cardinal.{0}) ^ Cardinal.aleph0 ≤
          Cardinal.mk ((u.1 : Filter ℕ).Product A) := by
        let enc (g : ℕ → Bool) : (u.1 : Filter ℕ).Product A :=
          ((fun i : ℕ =>
            (⟨bitCode (bLen i) g, lt_of_lt_of_le (bitCode_lt (bLen i) g) (bLen_pow i)⟩ : A i)) :
            (u.1 : Filter ℕ).Product A)
        have hencInj : Function.Injective enc := fun g₁ g₂ heq => by
          funext r
          have hcof : {i : ℕ | 2 ^ (r + 1) ≤ i + 1} ∈ u.1 :=
            (ultrafilter_nonp_iff u.1).1 u.2
              (Filter.mem_cofinite.2 ((Set.finite_le_nat (2 ^ (r + 1))).subset fun i hi => by
                have hi' : ¬ 2 ^ (r + 1) ≤ i + 1 := hi
                exact Nat.le_of_succ_le (Nat.le_of_lt (Nat.lt_of_not_ge hi'))))
          obtain ⟨i, hir, hgi⟩ :=
            Filter.nonempty_of_mem (Filter.inter_mem hcof (Quotient.exact heq))
          exact bitCode_inj (bLen i) g₁ g₂ (congrArg Fin.val hgi) r
            (lt_of_lt_of_le (Nat.lt_succ_self r) (bLen_mono (r + 1) i hir))
        have hle := Cardinal.mk_le_of_injective hencInj
        simpa only [Cardinal.mk_arrow, Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat,
          Cardinal.mk_nat, Cardinal.lift_id] using hle
      exact Cardinal.eq.1 ((le_antisymm hupp hlow).trans (by
        rw [Cardinal.mk_set, Cardinal.mk_nat]))
    refine ⟨A, inst, hne,
      fun φ hφ => isLClopen_boolClosure A
        (fun θ hθ => (firstOrder_isLClopen A θ (show θ.IsSigma1 0 by exact hθ)).2.1) hφ,
      ⟨phiInf L, (phiInf_meta L).1, (phiInf_meta L).2.1, (phiInf_meta L).2.2, ?_⟩,
      fun φ => isLClopenNonprincipal_of_const A
        (P := @SOSentence.Realize L (Set ℕ) (ptStruct L (Set ℕ) ∅) φ) fun u => by
          obtain ⟨e⟩ := hcardNP u
          have hL := upPtEqv L A (fun _ => 0) u.1 (∅ : Set ℕ) e
          exact (@sent_realize_eqv L _ _ _ (ptStruct L (Set ℕ) ∅) hL φ).symm⟩
    have htr : UltraproductTruthSet A (phiInf L) = {u : Ultrafilter ℕ | ∀ i : ℕ, u ≠ pure i} := by
      ext u
      change (phiInf L).Realize _ ↔ _
      rw [phiInf_realize]
      refine ⟨fun hinf i hi => ?_, fun hnp => ?_⟩
      · subst hi
        have _ := hinf
        let ePure := (upPureEqv (L := L) A i).toEquiv
        let _ : Infinite (A i) := Infinite.of_injective ePure ePure.injective
        exact not_finite (A i)
      · obtain ⟨e⟩ := hcardNP ⟨u, hnp⟩
        exact Infinite.of_injective e.symm e.symm.injective
    rw [IsLClopen, htr]
    exact nonprincipal_set_not_isClopen
  | succ n =>
    obtain ⟨μ, κ, hinf, hmono, _, hsup, hμRefl, hκNot, hth⟩ := exists_minimal_refl_witness n
    obtain ⟨blocks, hlen, hpos, mat, hmat⟩ := exists_psiBlocks n
    let A (i : ℕ) : Type := (κ i).out
    have hne : ∀ i, Nonempty (A i) := fun i => by
      have _ : Infinite (A i) := Cardinal.infinite_iff.2 (by rw [Cardinal.mk_out]; exact hinf i)
      exact inferInstance
    let a₀ (i : ℕ) : A i := Classical.choice (hne i)
    let inst (i : ℕ) : L.Structure (A i) := ptStruct L (A i) (a₀ i)
    have hμne : Nonempty μ.out := by
      have _ : Infinite μ.out := Cardinal.infinite_iff.2 (by
        rw [Cardinal.mk_out, ← hsup]
        exact le_trans (hinf 0) (le_trans (le_ciSup (Cardinal.bddAbove_of_small) 0)
          (Cardinal.self_le_power _ Cardinal.one_le_aleph0)))
      exact inferInstance
    let m₀ : μ.out := Classical.choice hμne
    have hcardNP : ∀ u : NonprincipalUltrafilter,
        Nonempty (((u.1 : Filter ℕ).Product A) ≃ μ.out) := fun u => by
      have hunb : ∀ m : ℕ, {i : ℕ | m ≤ i} ∈ u.1 := fun m =>
        (ultrafilter_nonp_iff u.1).1 u.2
          (Filter.mem_cofinite.2 ((Set.finite_le_nat m).subset fun i hi => by
            have hi' : ¬ m ≤ i := hi; exact Nat.le_of_lt (Nat.lt_of_not_ge hi')))
      have hc := ultraproduct_card_of_unbounded hinf hmono id hunb
      rw [hsup, ← Cardinal.mk_out μ] at hc
      exact Cardinal.eq.1 hc
    let ψ : SOSentence L := toPrenex L true blocks mat
    obtain ⟨hs, hp, he⟩ := toPrenexSentence_isSigma1 L blocks hpos mat
    rw [hlen] at hs
    refine ⟨A, inst, hne, ?_, ⟨ψ, hs, hp, he, ?_⟩, ?_⟩
    · intro φ hφ
      refine isLClopen_of_const A
        (P := @SOSentence.Realize L μ.out (ptStruct L μ.out m₀) φ) fun u => ?_
      by_cases hpr : ∃ i : ℕ, u = pure i
      · obtain ⟨i, rfl⟩ := hpr
        exact (sent_realize_eqv (upPureEqv A i) φ).symm.trans
          (ptBoolTransfer L (Nat.succ_pos n) (a₀ i) m₀ (hth i) hφ)
      · obtain ⟨e⟩ := hcardNP ⟨u, fun i hi => hpr ⟨i, hi⟩⟩
        have hL := upPtEqv L A a₀ u m₀ e
        exact (@sent_realize_eqv L _ _ _ (ptStruct L μ.out m₀) hL φ).symm
    · have htr : UltraproductTruthSet A ψ = {u : Ultrafilter ℕ | ∀ i : ℕ, u ≠ pure i} := by
        ext u
        refine ⟨fun h i hi => ?_, fun hnp => ?_⟩
        · subst hi
          have hi' := (sent_realize_eqv (upPureEqv A i) ψ).2 h
          exact hκNot i ((hmat (A i)).1 ((toPrenexSentence_realize true blocks mat).1 hi'))
        · obtain ⟨e⟩ := hcardNP ⟨u, hnp⟩
          have hL := upPtEqv L A a₀ u m₀ e
          have hμψ : @SOSentence.Realize L μ.out (ptStruct L μ.out m₀) ψ :=
            (@toPrenexSentence_realize L μ.out (ptStruct L μ.out m₀) true blocks mat).2
              ((hmat μ.out).2 hμRefl)
          exact (@sent_realize_eqv L _ _ _ (ptStruct L μ.out m₀) hL ψ).1 hμψ
      rw [IsLClopen, htr]
      exact nonprincipal_set_not_isClopen
    · intro φ
      refine isLClopenNonprincipal_of_const A
        (P := @SOSentence.Realize L μ.out (ptStruct L μ.out m₀) φ) fun u => ?_
      obtain ⟨e⟩ := hcardNP u
      have hL := upPtEqv L A a₀ u.1 m₀ e
      exact (@sent_realize_eqv L _ _ _ (ptStruct L μ.out m₀) hL φ).symm

/-! ## Section 11: Exact Factor-Cardinality Phase Transition -/
private theorem isExSOBlock_mono {L : FirstOrder.Language.{u, v}}
    {P Q : {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop}
    (hPQ : ∀ {ctx m} (φ : SOFormula L ctx m), P φ → Q φ) :
    ∀ {ctx m} {φ : SOFormula L ctx m}, IsExSOBlock P φ → IsExSOBlock Q φ
  | _, _, _, .base h => .base (hPQ _ h)
  | _, _, _, .exSO r h => .exSO r (isExSOBlock_mono hPQ h)

private theorem isAllSOBlock_mono {L : FirstOrder.Language.{u, v}}
    {P Q : {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop}
    (hPQ : ∀ {ctx m} (φ : SOFormula L ctx m), P φ → Q φ) :
    ∀ {ctx m} {φ : SOFormula L ctx m}, IsAllSOBlock P φ → IsAllSOBlock Q φ
  | _, _, _, .base h => .base (hPQ _ h)
  | _, _, _, .allSO r h => .allSO r (isAllSOBlock_mono hPQ h)

private theorem isSigma1_pi1_succ {L : FirstOrder.Language.{u, v}} :
    ∀ (n : ℕ),
      (∀ {ctx m} (φ : SOFormula L ctx m), φ.IsSigma1 n → φ.IsSigma1 (n + 1)) ∧
      (∀ {ctx m} (φ : SOFormula L ctx m), φ.IsPi1 n → φ.IsPi1 (n + 1))
  | 0 => ⟨fun _ h => .base h, fun _ h => .base h⟩
  | n + 1 =>
    ⟨fun _ h => isExSOBlock_mono (isSigma1_pi1_succ n).2 h,
     fun _ h => isAllSOBlock_mono (isSigma1_pi1_succ n).1 h⟩

private def PairUnaryLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => PUnit
    | 3 => PUnit
    | _ => Empty

private theorem pairUnaryLang_card_le_aleph0 : PairUnaryLang.card ≤ Cardinal.aleph0 := by
  have hinj : Function.Injective (fun s : PairUnaryLang.Symbols =>
      match s with | .inl ⟨_, f⟩ => Empty.elim f | .inr ⟨n, _⟩ => n) := by
    rintro (⟨_, f⟩ | ⟨n₁, r₁⟩) (⟨_, f⟩ | ⟨n₂, r₂⟩) h
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · dsimp only at h; subst h; congr 1
      match n₁ with
      | 1 | 3 => cases r₁; cases r₂; rfl
      | 0 | 2 | _ + 4 => exact Empty.elim r₁
  rw [FirstOrder.Language.card, ← Cardinal.mk_nat]
  exact Cardinal.mk_le_of_injective hinj

private noncomputable abbrev pairUnaryStruct (M : Type) (pi : M → M → M) (U : Set M) :
    PairUnaryLang.Structure M where
  funMap f := Empty.elim f
  RelMap {n} R xs :=
    match n, R with
    | 1, PUnit.unit => xs 0 ∈ U
    | 3, PUnit.unit => pi (xs 0) (xs 1) = xs 2
    | 0, r => Empty.elim r
    | 2, r => Empty.elim r
    | _ + 4, r => Empty.elim r

private def pairBijSent : PairUnaryLang.Sentence :=
  let r3 {k : ℕ} (a b c : Fin k) : PairUnaryLang.BoundedFormula Empty k :=
    @FirstOrder.Language.BoundedFormula.rel PairUnaryLang Empty k 3 PUnit.unit
      ![.var (.inr a), .var (.inr b), .var (.inr c)]
  let eqF {k : ℕ} (a b : Fin k) : PairUnaryLang.BoundedFormula Empty k :=
    .equal (.var (.inr a)) (.var (.inr b))
  let tot : PairUnaryLang.Sentence :=
    .all (.all (.ex ((r3 0 1 2) ⊓ .all ((r3 0 1 3).imp (eqF 3 2)))))
  let bij : PairUnaryLang.Sentence :=
    .all (.ex (.ex ((r3 1 2 0) ⊓
      .all (.all ((r3 3 4 0).imp ((eqF 3 1) ⊓ (eqF 4 2)))))))
  tot ⊓ bij

private theorem pairBijSent_realize (M : Type) [PairUnaryLang.Structure M] :
    pairBijSent.Realize M ↔
      ∃ pi : M → M → M,
        (∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧
        (∀ z, ∃ a b, pi a b = z) ∧
        (∀ a b c, FirstOrder.Language.Structure.RelMap (L := PairUnaryLang) (n := 3)
          PUnit.unit ![a, b, c] ↔ pi a b = c) := by
  let R (a b c : M) : Prop :=
    FirstOrder.Language.Structure.RelMap (L := PairUnaryLang) (n := 3) PUnit.unit ![a, b, c]
  have hiff : pairBijSent.Realize M ↔
      (∀ a b : M, ∃ c : M, R a b c ∧ ∀ c' : M, R a b c' → c' = c) ∧
      (∀ c : M, ∃ a b : M, R a b c ∧ ∀ a' b' : M, R a' b' c → a' = a ∧ b' = b) := by
    simp only [pairBijSent, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_ex,
      FirstOrder.Language.BoundedFormula.realize_imp]
    refine and_congr
      (forall_congr' fun a => forall_congr' fun b => exists_congr fun c =>
        and_congr (Iff.of_eq (congrArg
            (FirstOrder.Language.Structure.RelMap (L := PairUnaryLang) (n := 3) PUnit.unit)
            (fin3_eq a b c _ rfl rfl rfl)))
          (forall_congr' fun c' => imp_congr
            (Iff.of_eq (congrArg
              (FirstOrder.Language.Structure.RelMap (L := PairUnaryLang) (n := 3) PUnit.unit)
              (fin3_eq a b c' _ rfl rfl rfl))) Iff.rfl))
      (forall_congr' fun c => exists_congr fun a => exists_congr fun b =>
        and_congr (Iff.of_eq (congrArg
            (FirstOrder.Language.Structure.RelMap (L := PairUnaryLang) (n := 3) PUnit.unit)
            (fin3_eq a b c _ rfl rfl rfl)))
          (forall_congr' fun a' => forall_congr' fun b' => imp_congr
            (Iff.of_eq (congrArg
              (FirstOrder.Language.Structure.RelMap (L := PairUnaryLang) (n := 3) PUnit.unit)
              (fin3_eq a' b' c _ rfl rfl rfl))) Iff.rfl))
  rw [hiff]
  refine ⟨fun ⟨htot, hbij⟩ => ?_, fun ⟨pi, hinj, hsurj, hgr⟩ => ?_⟩
  · choose pi hpi huniq using htot
    refine ⟨pi, fun a₁ b₁ a₂ b₂ heq => ?_, fun c => ?_,
      fun a b c => ⟨fun h => (huniq a b c h).symm, fun h => h ▸ hpi a b⟩⟩
    · obtain ⟨a, b, _, hu⟩ := hbij (pi a₁ b₁)
      have h1 := hu a₁ b₁ (hpi a₁ b₁)
      have h2 := hu a₂ b₂ (heq ▸ hpi a₂ b₂)
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · obtain ⟨a, b, hab, _⟩ := hbij c
      exact ⟨a, b, (huniq a b c hab).symm⟩
  · exact ⟨fun a b => ⟨pi a b, (hgr a b _).2 rfl, fun c' hc' => ((hgr a b c').1 hc').symm⟩,
      fun c => let ⟨a, b, hab⟩ := hsurj c
        ⟨a, b, (hgr a b c).2 hab,
          fun a' b' h' => hinj a' b' a b (((hgr a' b' c).1 h').trans hab.symm)⟩⟩

private def pform1Compile :
    PForm 1 → {m : ℕ} → (ℕ → Fin m) → PairUnaryLang.BoundedFormula Empty m
  | .eq x y, _, σ => .equal (.var (.inr (σ x))) (.var (.inr (σ y)))
  | .mem _ x, m, σ =>
      @FirstOrder.Language.BoundedFormula.rel PairUnaryLang Empty m 1 PUnit.unit
        ![.var (.inr (σ x))]
  | .pair x y z, m, σ =>
      @FirstOrder.Language.BoundedFormula.rel PairUnaryLang Empty m 3 PUnit.unit
        ![.var (.inr (σ x)), .var (.inr (σ y)), .var (.inr (σ z))]
  | .neg q, _, σ => (pform1Compile q σ).not
  | .conj q r, _, σ => (pform1Compile q σ) ⊓ (pform1Compile r σ)
  | .ex x q, m, σ =>
      .ex (pform1Compile q fun y => if y = x then Fin.last m else (σ y).castSucc)

private theorem pform1Compile_realize {M : Type} (pi : M → M → M) (U : Set M) :
    ∀ (p : PForm 1) {m : ℕ} (σ : ℕ → Fin m) (xs : Fin m → M),
      @FirstOrder.Language.BoundedFormula.Realize PairUnaryLang M (pairUnaryStruct M pi U)
        Empty m (pform1Compile p σ) Empty.elim xs ↔
      p.eval pi ![U] (fun y => xs (σ y))
  | .eq _ _, _, _, _ => Iff.rfl
  | .mem t _, _, _, _ => by
      let _ : PairUnaryLang.Structure M := pairUnaryStruct M pi U
      cases Fin.eq_zero t; exact Iff.rfl
  | .pair _ _ _, _, _, _ => Iff.rfl
  | .neg q, _, σ, xs => by
      let _ : PairUnaryLang.Structure M := pairUnaryStruct M pi U
      exact FirstOrder.Language.BoundedFormula.realize_not.trans
        (not_congr (pform1Compile_realize pi U q σ xs))
  | .conj q r, _, σ, xs => by
      let _ : PairUnaryLang.Structure M := pairUnaryStruct M pi U
      exact FirstOrder.Language.BoundedFormula.realize_inf.trans
        (and_congr (pform1Compile_realize pi U q σ xs) (pform1Compile_realize pi U r σ xs))
  | .ex x q, m, σ, xs => by
      let _ : PairUnaryLang.Structure M := pairUnaryStruct M pi U
      refine FirstOrder.Language.BoundedFormula.realize_ex.trans (exists_congr fun a =>
        (pform1Compile_realize pi U q _ (Fin.snoc xs a)).trans ?_)
      have hv : (fun y => (Fin.snoc (α := fun _ => M) xs a)
          (if y = x then Fin.last m else (σ y).castSucc)) =
          Function.update (fun y => xs (σ y)) x a := funext fun y => by
        by_cases h : y = x
        · subst h; rw [if_pos rfl, Function.update_self]
          exact Fin.snoc_last (α := fun _ => M) a xs
        · rw [if_neg h, Function.update_of_ne h]
          exact Fin.snoc_castSucc (α := fun _ => M) a xs (σ y)
      rw [hv]

private def pform1ToSent (p : PForm 1) : PairUnaryLang.Sentence :=
  .ex (pform1Compile p fun _ => (0 : Fin 1))

private theorem pform1ToSent_realize {M : Type} (pi : M → M → M) (U : Set M) (p : PForm 1) :
    @FirstOrder.Language.Sentence.Realize PairUnaryLang M (pairUnaryStruct M pi U)
      (pform1ToSent p) ↔
      ∃ d : M, p.eval pi ![U] (fun _ => d) := by
  let _ : PairUnaryLang.Structure M := pairUnaryStruct M pi U
  simp only [pform1ToSent, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_ex]
  refine exists_congr fun d => ?_
  have he : (default : Empty → M) = Empty.elim := funext fun e => Empty.elim e
  rw [he]
  refine (pform1Compile_realize pi U p (fun _ => (0 : Fin 1)) (Fin.snoc default d)).trans ?_
  have h0 : (fun _ : ℕ => Fin.snoc (α := fun _ => M) (default : Fin 0 → M) d 0) = fun _ => d :=
    funext fun _ => Fin.snoc_last (α := fun _ => M) d (default : Fin 0 → M)
  rw [h0]

private theorem pairUnaryStruct_eq (M : Type) [inst : PairUnaryLang.Structure M]
    (pi : M → M → M)
    (hgr : ∀ a b c, FirstOrder.Language.Structure.RelMap (L := PairUnaryLang) (n := 3)
      PUnit.unit ![a, b, c] ↔ pi a b = c) :
    inst = pairUnaryStruct M pi
      {a : M | FirstOrder.Language.Structure.RelMap (L := PairUnaryLang) (n := 1)
        PUnit.unit ![a]} := by
  cases inst with
  | mk fm rm =>
    congr
    · funext _ f; exact Empty.elim f
    · funext n R xs
      match n, R with
      | 1, PUnit.unit =>
        exact propext (Iff.of_eq (congrArg (@rm 1 PUnit.unit) (fin1_eq (xs 0) xs rfl)))
      | 3, PUnit.unit =>
        exact propext ((Iff.of_eq (congrArg (@rm 3 PUnit.unit)
          (fin3_eq (xs 0) (xs 1) (xs 2) xs rfl rfl rfl))).trans (hgr (xs 0) (xs 1) (xs 2)))
      | 0, r => exact Empty.elim r
      | 2, r => exact Empty.elim r
      | _ + 4, r => exact Empty.elim r

private theorem genSigma1_one_ultrapower_nat (u : Ultrafilter ℕ)
    (φ : SOSentence FirstOrder.Language.empty) (hφ : φ.IsGenSigma1 1) :
    @SOSentence.Realize FirstOrder.Language.empty ((u : Filter ℕ).Product (fun _ => ℕ))
      (emptyStruct _) φ ↔
      @SOSentence.Realize FirstOrder.Language.empty ℕ (emptyStruct ℕ) φ := by
  let M : Type := (u : Filter ℕ).Product (fun _ => ℕ)
  have hMinf : Infinite M :=
    Infinite.of_injective (fun k : ℕ => ((fun _ : ℕ => k) : M)) fun k₁ k₂ h => by
      obtain ⟨_, hk⟩ := Filter.nonempty_of_mem (Quotient.exact h); exact hk
  let _ := hMinf
  obtain ⟨p, hp⟩ := compileGenStep 0 φ hφ
  have hsat : ∀ (X : Type) [Infinite X] (pi : X → X → X),
      (∀ a₁ b₁ a₂ b₂, pi a₁ b₁ = pi a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) →
      (∀ z, ∃ a b, pi a b = z) →
      (@SOSentence.Realize FirstOrder.Language.empty X (emptyStruct X) φ ↔
        ∃ U : Set X, ∃ d : X, p.eval pi ![U] (fun _ => d)) := by
    intro X _ pi hinj hsurj
    have h1 : ∀ (U : Set X) (d : X),
        p.eval pi (joinEnv (Fin.cons U Fin.elim0)
          (encEnv pi (empEnv X))) (fun _ => d) ↔
        p.eval pi ![U] (fun _ => d) := fun U d =>
      Iff.of_eq (congrArg (fun E => p.eval pi E (fun _ => d)) (funext fun i => by
        have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
        subst hi0; rfl))
    have h0 : ∀ d : X, (fun i : Fin 0 => (fun _ : ℕ => d) (0 - 1 - i.1)) = Fin.elim0 :=
      fun _ => funext fun i => Fin.elim0 i
    refine ⟨fun h => ?_, fun ⟨U, d, hd⟩ => ?_⟩
    · have d₀ : X := Classical.arbitrary X
      obtain ⟨U, hUd⟩ := (hp X pi hinj hsurj (empEnv X) (fun _ => d₀)).2
        (by simpa only [SOSentence.Realize, h0 d₀] using h)
      exact ⟨U, d₀, (h1 U d₀).1 hUd⟩
    · have h' := (hp X pi hinj hsurj (empEnv X) (fun _ => d)).1
        ⟨U, (h1 U d).2 hd⟩
      simpa only [SOSentence.Realize, h0 d] using h'
  let θ : PairUnaryLang.Sentence := pairBijSent ⊓ pform1ToSent p
  refine ⟨fun hM => ?_, fun hN => ?_⟩
  · -- Downward: `M` to a countable elementary substructure `S ≃ ℕ` via Lowenheim-Skolem.
    let PM := mkPairingData M
    obtain ⟨U, d, hd⟩ := (hsat M PM.pi PM.pi_inj PM.pi_surj).1 hM
    let instM : PairUnaryLang.Structure M := pairUnaryStruct M PM.pi U
    have hθM : θ.Realize M := FirstOrder.Language.BoundedFormula.realize_inf.2
      ⟨(pairBijSent_realize M).2 ⟨PM.pi, PM.pi_inj, PM.pi_surj, fun _ _ _ => Iff.rfl⟩,
       (pform1ToSent_realize PM.pi U p).2 ⟨d, hd⟩⟩
    obtain ⟨S, _, hScard⟩ :=
      FirstOrder.Language.exists_elementarySubstructure_card_eq.{0, 0, 0, 0}
        (L := PairUnaryLang) (M := M) (∅ : Set M) Cardinal.aleph0 le_rfl
        (by simp only [Cardinal.mk_eq_zero (∅ : Set M), Cardinal.lift_zero, zero_le])
        (by simpa only [Cardinal.lift_id, Cardinal.lift_aleph0] using pairUnaryLang_card_le_aleph0)
        (by simpa only [Cardinal.lift_id, Cardinal.lift_aleph0] using Cardinal.infinite_iff.1 hMinf)
    have hScard' : Cardinal.mk S = Cardinal.aleph0 := by
      simpa only [Cardinal.lift_id, Cardinal.lift_aleph0] using hScard
    have hθS := FirstOrder.Language.BoundedFormula.realize_inf.1
      ((S.subtype.map_sentence θ).2 hθM)
    obtain ⟨eSN⟩ := Cardinal.eq.1 (hScard'.trans Cardinal.mk_nat.symm)
    let _ : FirstOrder.Language.empty.Structure S := emptyStruct S
    let _ : FirstOrder.Language.empty.Structure ℕ := emptyStruct ℕ
    obtain ⟨piS, hinjS, hsurjS, hgrS⟩ := (pairBijSent_realize S).1 hθS.1
    let US : Set S := {a : S | FirstOrder.Language.Structure.RelMap (L := PairUnaryLang) (n := 1)
      PUnit.unit ![a]}
    have hinstS : (inferInstance : PairUnaryLang.Structure S) = pairUnaryStruct S piS US :=
      pairUnaryStruct_eq S piS hgrS
    have hpS : @FirstOrder.Language.Sentence.Realize PairUnaryLang S (pairUnaryStruct S piS US)
        (pform1ToSent p) := hinstS ▸ hθS.2
    have _ : Infinite S := Infinite.of_injective eSN.symm eSN.symm.injective
    have hφS : @SOSentence.Realize FirstOrder.Language.empty S (emptyStruct S) φ :=
      (hsat S piS hinjS hsurjS).2 ⟨US, (pform1ToSent_realize piS US p).1 hpS⟩
    let eL : FirstOrder.Language.empty.Equiv S ℕ :=
      @FirstOrder.Language.Equiv.mk FirstOrder.Language.empty S ℕ (emptyStruct S) (emptyStruct ℕ)
        eSN (fun f => Empty.elim f) (fun r => Empty.elim r)
    exact (@sent_realize_eqv FirstOrder.Language.empty S ℕ (emptyStruct S) (emptyStruct ℕ)
      eL φ).2 hφS
  · -- Upward: constant internal ultrapower `∏_u (ℕ, cPair, U)` via Los's theorem.
    have hcInj : ∀ a₁ b₁ a₂ b₂, cPair a₁ b₁ = cPair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ :=
      fun _ _ _ _ h => cPair_injective h
    obtain ⟨U, d, hd⟩ := (hsat ℕ cPair hcInj cPair_surjective).1 hN
    let _ : PairUnaryLang.Structure ℕ := pairUnaryStruct ℕ cPair U
    have hθi : ∀ _ : ℕ, θ.Realize ℕ := fun _ =>
      FirstOrder.Language.BoundedFormula.realize_inf.2
        ⟨(pairBijSent_realize ℕ).2 ⟨cPair, hcInj, cPair_surjective, fun _ _ _ => Iff.rfl⟩,
          (pform1ToSent_realize cPair U p).2 ⟨d, hd⟩⟩
    have hθM := FirstOrder.Language.BoundedFormula.realize_inf.1
      ((FirstOrder.Language.Ultraproduct.sentence_realize (u := u) (M := fun _ : ℕ => ℕ) θ).2
        (Filter.Eventually.of_forall hθi))
    obtain ⟨piM, hinjM, hsurjM, hgrM⟩ := (pairBijSent_realize M).1 hθM.1
    let UM : Set M := {a : M | FirstOrder.Language.Structure.RelMap (L := PairUnaryLang) (n := 1)
      PUnit.unit ![a]}
    have hinstM : (inferInstance : PairUnaryLang.Structure M) = pairUnaryStruct M piM UM :=
      pairUnaryStruct_eq M piM hgrM
    have hpM : @FirstOrder.Language.Sentence.Realize PairUnaryLang M (pairUnaryStruct M piM UM)
        (pform1ToSent p) := hinstM ▸ hθM.2
    exact (hsat M piM hinjM hsurjM).2 ⟨UM, (pform1ToSent_realize piM UM p).1 hpM⟩

private noncomputable def finEquivOfCard {X : Type} [Finite X] {m : ℕ} (h : Nat.card X = m) :
    X ≃ Fin m :=
  let _ := Fintype.ofFinite X
  Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans h)

private theorem two_pow_le_up {A : ℕ → Type} [∀ i, Nonempty (A i)]
    {u : NonprincipalUltrafilter} {s : Set ℕ} (hs : s ∈ u.1)
    (hinf : ∀ i ∈ s, Infinite (A i) ∨ 2 ^ bLen i ≤ Nat.card (A i)) :
    (2 : Cardinal.{0}) ^ Cardinal.aleph0 ≤ Cardinal.mk ((u.1 : Filter ℕ).Product A) := by
  classical
  let pick (i : ℕ) (g : ℕ → Bool) : A i :=
    if hi : Infinite (A i) then
      (@Infinite.natEmbedding (A i) hi) (bitCode (bLen i) g)
    else if h2 : 2 ^ bLen i ≤ Nat.card (A i) then
      have _ : Finite (A i) := not_infinite_iff_finite.1 hi
      (finEquivOfCard (X := A i) rfl).symm
        ⟨bitCode (bLen i) g, lt_of_lt_of_le (bitCode_lt (bLen i) g) h2⟩
    else Classical.arbitrary (A i)
  let enc (g : ℕ → Bool) : (u.1 : Filter ℕ).Product A :=
    ((fun i => pick i g) : (u.1 : Filter ℕ).Product A)
  have hencInj : Function.Injective enc := fun g₁ g₂ heq => by
    funext r
    have hcof : {i : ℕ | 2 ^ (r + 1) ≤ i + 1} ∈ u.1 :=
      (ultrafilter_nonp_iff u.1).1 u.2
        ((Set.finite_le_nat (2 ^ (r + 1))).subset fun i hi => by
          have hi' : ¬ 2 ^ (r + 1) ≤ i + 1 := hi
          exact le_of_lt (lt_of_not_ge fun h => hi' (le_trans h (Nat.le_succ i))))
    obtain ⟨i, ⟨his, hir⟩, hgi⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hs hcof) (Quotient.exact heq))
    have hrl : r < bLen i := lt_of_lt_of_le (Nat.lt_succ_self r) (bLen_mono (r + 1) i hir)
    have hcode : bitCode (bLen i) g₁ = bitCode (bLen i) g₂ := by
      change pick i g₁ = pick i g₂ at hgi; dsimp only [pick] at hgi
      by_cases hi : Infinite (A i)
      · rw [dif_pos hi, dif_pos hi] at hgi
        exact (@Infinite.natEmbedding (A i) hi).injective hgi
      · have _ : Finite (A i) := not_infinite_iff_finite.1 hi
        have h2 : 2 ^ bLen i ≤ Nat.card (A i) := (hinf i his).resolve_left hi
        rw [dif_neg hi, dif_neg hi, dif_pos h2, dif_pos h2] at hgi
        exact congrArg Fin.val ((finEquivOfCard (X := A i) rfl).symm.injective hgi)
    exact bitCode_inj (bLen i) g₁ g₂ hcode r hrl
  have hle := Cardinal.mk_le_of_injective hencInj
  rw [Cardinal.mk_arrow, Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat,
    Cardinal.mk_nat] at hle
  simpa only [Cardinal.lift_id] using hle

private theorem not_cnt_of_two_pow {X : Type}
    (h : (2 : Cardinal.{0}) ^ Cardinal.aleph0 ≤ Cardinal.mk X) : ¬ Countable X := fun hc =>
  not_lt_of_ge (le_trans h (Cardinal.mk_le_aleph0_iff.2 hc)) (Cardinal.cantor Cardinal.aleph0)

private theorem closeNFO_eval_indep {M : Type w} {ctx : List ℕ} (E : RelEnv M ctx)
    (φ : NFO ctx) (d₁ d₂ : M) :
    (closeNFO φ).eval E (fun _ => d₁) ↔ (closeNFO φ).eval E (fun _ => d₂) :=
  allVars_congr E (closeNFO φ) [] (closeNFO_allVarsIn φ) _ _
    fun _ h => False.elim (List.not_mem_nil h)

private theorem closeNFO_forall_iff {M : Type} [Nonempty M] {ctx : List ℕ} (E : RelEnv M ctx)
    (φ : NFO ctx) :
    (∀ d : M, (closeNFO φ).eval E (fun _ => d)) ↔ ∀ d : M, φ.eval E (fun _ => d) := by
  have d₀ : M := Classical.arbitrary M
  have h1 : ∀ d a : M,
      (fixZ [0] φ.protectZero).eval E (Function.update (fun _ => d) 0 a) ↔
        φ.eval E (fun _ => a) := fun d a =>
    (eval_fixFreeToZero [0] E φ.protectZero φ.protectZero_noBindZero _).trans (by
      have hv : (fun x => if x ∈ ([0] : List ℕ) then Function.update (fun _ => d) 0 a x
          else Function.update (fun _ => d) 0 a 0) = fun _ => a := funext fun x => by
        by_cases hx : x ∈ ([0] : List ℕ)
        · rw [if_pos hx, List.mem_singleton.1 hx, Function.update_self]
        · rw [if_neg hx, Function.update_self]
      rw [hv]
      exact (NFO.eval_protectZero E φ (fun _ => a)).trans
        (Iff.of_eq (congrArg (φ.eval E) (funext fun x => by by_cases h : x = 0 <;> simp [h]))))
  exact ⟨fun h a => (h1 d₀ a).1 (h d₀ a), fun h d a => (h1 d a).2 (h a)⟩

theorem countable_witness_rank_one (L : FirstOrder.Language.{u, v}) :
    ∃ (A : ℕ → Type) (_ : ∀ i, L.Structure (A i)),
      (∀ i, Nonempty (A i)) ∧ (∀ i, Countable (A i)) ∧
      (∀ φ : SOSentence L, IsBoolGenSigma1 1 φ → IsLClopen A φ) ∧
      (∃ ψ : SOSentence L, ψ.IsSigma1 2 ∧ ψ.HasPosArities ∧ ψ.IsPureEquality ∧
        ¬ IsLClopen A ψ ∧ IsClosed (UltraproductTruthSet A ψ) ∧
        ¬ IsOpen (UltraproductTruthSet A ψ)) ∧
      (∃ χ : SOSentence L, χ.IsPi1 2 ∧ χ.HasPosArities ∧ χ.IsPureEquality ∧
        ¬ IsLClopen A χ ∧ IsOpen (UltraproductTruthSet A χ) ∧
        ¬ IsClosed (UltraproductTruthSet A χ)) := by
  let A : ℕ → Type := fun _ => ℕ
  let inst (i : ℕ) : L.Structure (A i) := ptStruct L (A i) (0 : ℕ)
  have hcl1 : ∀ φ : SOSentence L, IsBoolGenSigma1 1 φ → @IsLClopen L A inst φ := fun φ hφ => by
    refine @isLClopen_of_const L A inst φ
      (@SOSentence.Realize L ℕ (ptStruct L ℕ 0) φ) fun u => ?_
    let p₀ : (u : Filter ℕ).Product A := ((fun _ : ℕ => (0 : ℕ)) : (u : Filter ℕ).Product A)
    have heq := @sent_realize_eqv L _ _
      (@FirstOrder.Language.Ultraproduct.structure ℕ A u L inst) (ptStruct L _ p₀)
      (upPtEqv L A (fun _ : ℕ => (0 : ℕ)) u p₀ (Equiv.refl _)) φ
    exact heq.symm.trans (ptBoolTransfer L le_rfl p₀ (0 : ℕ)
      (fun θ hθ => genSigma1_one_ultrapower_nat u θ hθ) hφ)
  let matC : NFO (bCtx [[1, 1, 2], [1, 2]] []) := closeNFO uncountableMat
  let ψ : SOSentence L := toPrenex L true [[1, 1, 2], [1, 2]] matC
  let χ : SOSentence L := toPrenex L false [[1, 1, 2], [1, 2]] matC.neg
  have hpos : ∀ bs ∈ ([[1, 1, 2], [1, 2]] : List (List ℕ)), ∀ r ∈ bs, 0 < r := by
    intro bs hbs r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbs
    rcases hbs with rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega)
  let uSt (u : Ultrafilter ℕ) : L.Structure ((u : Filter ℕ).Product A) :=
    @FirstOrder.Language.Ultraproduct.structure ℕ A u L inst
  let d₀ (u : Ultrafilter ℕ) : (u : Filter ℕ).Product A :=
    ((fun _ : ℕ => (0 : ℕ)) : (u : Filter ℕ).Product A)
  have hψreal : ∀ u : Ultrafilter ℕ,
      @SOSentence.Realize L _ (uSt u) ψ ↔ ¬ Countable ((u : Filter ℕ).Product A) := fun u =>
    (@toPrenexSentence_realize L _ (uSt u) true _ matC).trans
      ((evalBlocks_congr true _ fun B =>
        @closeNFO_forall_iff ((u : Filter ℕ).Product A) ⟨d₀ u⟩ _ _ uncountableMat).trans
        ((@toPrenexSentence_realize L _ (uSt u) true _ uncountableMat).symm.trans
          (@phiUncountable_realize L _ (uSt u) ⟨d₀ u⟩)))
  have hχneg : ∀ u : Ultrafilter ℕ,
      @SOSentence.Realize L _ (uSt u) χ ↔ ¬ @SOSentence.Realize L _ (uSt u) ψ := fun u => by
    rw [@toPrenexSentence_realize L _ (uSt u), @toPrenexSentence_realize L _ (uSt u)]
    refine (evalBlocks_congr false _ fun B => ?_).trans (evalBlocks_neg true _ _)
    exact ⟨fun h hall => h (d₀ u) (hall (d₀ u)),
      fun hn d hs => hn fun d' => (closeNFO_eval_indep _ uncountableMat d d').1 hs⟩
  have htrΨ : @UltraproductTruthSet L A inst ψ = {u : Ultrafilter ℕ | ∀ i : ℕ, u ≠ pure i} := by
    ext u
    exact (hψreal u).trans ⟨fun hnc i hi => by
        subst hi
        exact hnc (Function.Surjective.countable
          (@FirstOrder.Language.Equiv.toEquiv L _ _ (uSt (pure i)) (inst i)
            (@upPureEqv L A inst (fun _ => ⟨(0 : ℕ)⟩) i)).symm.surjective),
      fun hnp => not_cnt_of_two_pow
        (two_pow_le_up (u := ⟨u, hnp⟩) Filter.univ_mem fun _ _ =>
          Or.inl inferInstance)⟩
  have htrΧ : @UltraproductTruthSet L A inst χ = (@UltraproductTruthSet L A inst ψ)ᶜ :=
    Set.ext hχneg
  have hclΨ : IsClosed (@UltraproductTruthSet L A inst ψ) := htrΨ ▸ nonprincipal_set_isClosed
  have hnclΨ : ¬ @IsLClopen L A inst ψ := fun hc => nonprincipal_set_not_isClopen (htrΨ ▸ hc)
  have hnopΨ : ¬ IsOpen (@UltraproductTruthSet L A inst ψ) := fun ho => hnclΨ ⟨hclΨ, ho⟩
  obtain ⟨hψ1, hψ2, hψ3⟩ := toPrenexSentence_isSigma1 L _ hpos matC
  obtain ⟨hχ1, hχ2, hχ3⟩ := toPrenexSentence_isPi1 L _ hpos matC.neg
  refine ⟨A, inst, fun _ => ⟨0⟩, fun _ => inferInstance, hcl1,
    ⟨ψ, hψ1, hψ2, hψ3, hnclΨ, hclΨ, hnopΨ⟩,
    ⟨χ, hχ1, hχ2, hχ3,
      fun hc => hnclΨ (by
        change IsClopen _
        rw [← compl_compl (@UltraproductTruthSet L A inst ψ), ← htrΧ]; exact hc.compl),
      htrΧ ▸ hclΨ.isOpen_compl,
      fun hc => hnopΨ (isClosed_compl_iff.1 (htrΧ ▸ hc))⟩⟩

/-! ### Finite-Model Second-Order Quantifier Elimination and Collapse Theorems -/
private def TermAgree {L : FirstOrder.Language.{u, v}} {M : Type}
    (I₁ I₂ : L.Structure M) {m : ℕ} : L.Term (Fin m) → Prop
  | .var _ => True
  | .func f ts => (@FirstOrder.Language.Structure.funMap L M I₁ _ f =
      @FirstOrder.Language.Structure.funMap L M I₂ _ f) ∧ ∀ j, TermAgree I₁ I₂ (ts j)

private def FormAgree {L : FirstOrder.Language.{u, v}} {M : Type}
    (I₁ I₂ : L.Structure M) : {ctx : List ℕ} → {m : ℕ} → SOFormula L ctx m → Prop
  | _, _, .falsum => True
  | _, _, .equal t₁ t₂ => TermAgree I₁ I₂ t₁ ∧ TermAgree I₁ I₂ t₂
  | _, _, .rel R ts => (@FirstOrder.Language.Structure.RelMap L M I₁ _ R =
      @FirstOrder.Language.Structure.RelMap L M I₂ _ R) ∧ ∀ j, TermAgree I₁ I₂ (ts j)
  | _, _, .relVar _ ts => ∀ j, TermAgree I₁ I₂ (ts j)
  | _, _, .imp a b => FormAgree I₁ I₂ a ∧ FormAgree I₁ I₂ b
  | _, _, .allFO a => FormAgree I₁ I₂ a
  | _, _, .allSO _ a => FormAgree I₁ I₂ a
  | _, _, .exSO _ a => FormAgree I₁ I₂ a

private theorem termAgree_realize {L : FirstOrder.Language.{u, v}} {M : Type}
    {I₁ I₂ : L.Structure M} {m : ℕ} (v : Fin m → M) :
    ∀ {t : L.Term (Fin m)}, TermAgree I₁ I₂ t →
      @FirstOrder.Language.Term.realize L M I₁ _ v t =
        @FirstOrder.Language.Term.realize L M I₂ _ v t
  | .var _, _ => rfl
  | .func _ _, ⟨hf, hts⟩ => by
      change I₁.funMap _ _ = I₂.funMap _ _
      rw [hf]; exact congrArg _ (funext fun j => termAgree_realize v (hts j))

private theorem formAgree_realize {L : FirstOrder.Language.{u, v}} {M : Type}
    {I₁ I₂ : L.Structure M} :
    ∀ {ctx : List ℕ} {m : ℕ} {φ : SOFormula L ctx m}, FormAgree I₁ I₂ φ →
      ∀ (env : RelEnv M ctx) (v : Fin m → M),
        (@SOFormula.Realize L M I₁ _ _ φ env v ↔ @SOFormula.Realize L M I₂ _ _ φ env v)
  | _, _, .falsum, _, _, _ => Iff.rfl
  | _, _, .equal _ _, h, _, v => by
      change _ = _ ↔ _ = _; rw [termAgree_realize v h.1, termAgree_realize v h.2]
  | _, _, .rel _ _, h, _, v => by
      change I₁.RelMap _ _ ↔ I₂.RelMap _ _
      rw [h.1]; exact Iff.of_eq (congrArg _ (funext fun j => termAgree_realize v (h.2 j)))
  | _, _, .relVar j _, hts, env, v =>
      Iff.of_eq (congrArg (· ∈ env.get j) (funext fun k => termAgree_realize v (hts k)))
  | _, _, .imp a b, h, env, v =>
      imp_congr (formAgree_realize (φ := a) h.1 env v) (formAgree_realize (φ := b) h.2 env v)
  | _, _, .allFO a, h, env, v =>
      forall_congr' fun x => formAgree_realize (φ := a) h env (Fin.cons x v)
  | _, _, .allSO _ a, h, env, v =>
      forall_congr' fun S => formAgree_realize (φ := a) h (S, env) v
  | _, _, .exSO _ a, h, env, v =>
      exists_congr fun S => formAgree_realize (φ := a) h (S, env) v

private abbrev pullStruct {L : FirstOrder.Language.{u, v}} {M N : Type} [L.Structure N]
    (e : M ≃ N) : L.Structure M where
  funMap f xs := e.symm (FirstOrder.Language.Structure.funMap f (e ∘ xs))
  RelMap R xs := FirstOrder.Language.Structure.RelMap R (e ∘ xs)

private def pullStructEquiv {L : FirstOrder.Language.{u, v}} {M N : Type} [inst : L.Structure N]
    (e : M ≃ N) : @FirstOrder.Language.Equiv L M N (pullStruct e) inst :=
  let _ : L.Structure M := pullStruct e
  { toEquiv := e
    map_fun' := fun _ _ => e.apply_symm_apply _
    map_rel' := fun _ _ => Iff.rfl }

private theorem bounded_mem_so_los {L : FirstOrder.Language.{u, v}} (A : ℕ → Type)
    [∀ i, L.Structure (A i)] [∀ i, Nonempty (A i)] {u : Ultrafilter ℕ} {K : ℕ}
    {s : Set ℕ} (hsu : s ∈ u) (hs : ∀ i ∈ s, Finite (A i) ∧ Nat.card (A i) ≤ K)
    (φ : SOSentence L) :
    φ.Realize ((u : Filter ℕ).Product A) ↔ {i : ℕ | φ.Realize (A i)} ∈ u := by
  have hcov : s ⊆ ⋃ m ∈ Finset.range (K + 1), {i ∈ s | Nat.card (A i) = m} := fun i hi =>
    Set.mem_iUnion₂.2 ⟨Nat.card (A i), Finset.mem_range.2 (Nat.lt_succ_of_le (hs i hi).2),
      hi, rfl⟩
  obtain ⟨m, _, hmu⟩ := (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).1
    (Filter.mem_of_superset hsu hcov)
  obtain ⟨i₀, hi₀s, hi₀c⟩ := Filter.nonempty_of_mem hmu
  have hfin₀ : Finite (A i₀) := (hs i₀ hi₀s).1
  have hmpos : 0 < m := hi₀c ▸ @Nat.card_pos (A i₀) _ hfin₀
  have _ : NeZero m := ⟨Nat.ne_of_gt hmpos⟩
  classical
  have heq : ∀ i, ∃ _ : Fin m ≃ (if i ∈ s ∧ Nat.card (A i) = m then A i else Fin m), True :=
    fun i => by
      by_cases h : i ∈ s ∧ Nat.card (A i) = m
      · rw [if_pos h]
        have _ : Finite (A i) := (hs i h.1).1
        exact ⟨(finEquivOfCard h.2).symm, trivial⟩
      · rw [if_neg h]; exact ⟨Equiv.refl (Fin m), trivial⟩
  let eOf (i : ℕ) (h : i ∈ s ∧ Nat.card (A i) = m) : Fin m ≃ A i := by
    have he := (heq i).choose; rwa [if_pos h] at he
  let I : ℕ → L.Structure (Fin m) := fun i =>
    if h : i ∈ s ∧ Nat.card (A i) = m then pullStruct (L := L) (eOf i h)
    else pullStruct (L := L) (eOf i₀ ⟨hi₀s, hi₀c⟩)
  let cEmb (y : Fin m) : (u : Filter ℕ).Product A :=
    ((fun i => if h : i ∈ s ∧ Nat.card (A i) = m then eOf i h y
               else Classical.arbitrary (A i)) : (u : Filter ℕ).Product A)
  have hcInj : Function.Injective cEmb := fun y₁ y₂ h => by
    obtain ⟨i, hi1, hi2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmu (Quotient.exact h))
    change (if h : i ∈ s ∧ Nat.card (A i) = m then eOf i h y₁ else _) =
      (if h : i ∈ s ∧ Nat.card (A i) = m then eOf i h y₂ else _) at hi2
    have hi1' : i ∈ s ∧ Nat.card (A i) = m := hi1
    rw [dif_pos hi1', dif_pos hi1'] at hi2
    exact (eOf i hi1).injective hi2
  have hcSurj : Function.Surjective cEmb := fun q => Quotient.inductionOn q fun g => by
    have hcov2 : {i ∈ s | Nat.card (A i) = m} ⊆
        ⋃ y ∈ (Finset.univ : Finset (Fin m)),
          {i | ∃ h : i ∈ s ∧ Nat.card (A i) = m, eOf i h y = g i} := fun i hi =>
      Set.mem_iUnion₂.2 ⟨(eOf i hi).symm (g i), Finset.mem_univ _, hi,
        (eOf i hi).apply_symm_apply (g i)⟩
    obtain ⟨y, _, hyu⟩ := (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).1
      (Filter.mem_of_superset hmu hcov2)
    exact ⟨y, Quotient.sound (Filter.mem_of_superset hyu fun i ⟨hi, he⟩ =>
      (dif_pos hi).trans he)⟩
  let eP : Fin m ≃ (u : Filter ℕ).Product A := Equiv.ofBijective cEmb ⟨hcInj, hcSurj⟩
  let Iu : L.Structure (Fin m) := pullStruct (L := L) eP
  have hfun : ∀ {k : ℕ} (f : L.Functions k) (xs : Fin k → Fin m),
      {i : ℕ | @FirstOrder.Language.Structure.funMap L (Fin m) (I i) _ f xs =
        @FirstOrder.Language.Structure.funMap L (Fin m) Iu _ f xs} ∈ (u : Filter ℕ) := by
    intro k f xs
    let y : Fin m := @FirstOrder.Language.Structure.funMap L (Fin m) Iu _ f xs
    have hy : FirstOrder.Language.Structure.funMap f (eP ∘ xs) = eP y :=
      (eP.apply_symm_apply _).symm
    have hfc : FirstOrder.Language.Structure.funMap f (eP ∘ xs) =
        ((fun i => FirstOrder.Language.Structure.funMap f fun j =>
          if h : i ∈ s ∧ Nat.card (A i) = m then eOf i h (xs j)
          else Classical.arbitrary (A i)) : (u : Filter ℕ).Product A) :=
      FirstOrder.Language.Ultraproduct.funMap_cast f _
    refine Filter.mem_of_superset (Filter.inter_mem hmu (Quotient.exact (hfc.symm.trans hy)))
      fun i ⟨hi, he⟩ => ?_
    change FirstOrder.Language.Structure.funMap f _ =
      (if h : i ∈ s ∧ Nat.card (A i) = m then eOf i h y else _) at he
    have hxs : (fun j => if h : i ∈ s ∧ Nat.card (A i) = m then eOf i h (xs j)
        else Classical.arbitrary (A i)) = eOf i hi ∘ xs := funext fun _ => dif_pos hi
    have hi' : i ∈ s ∧ Nat.card (A i) = m := hi
    rw [hxs, dif_pos hi'] at he
    have hIi : I i = pullStruct (L := L) (eOf i hi) := dif_pos hi
    exact (congrArg (fun st : L.Structure (Fin m) =>
      @FirstOrder.Language.Structure.funMap L (Fin m) st _ f xs) hIi).trans
      (by change (eOf i hi).symm (FirstOrder.Language.Structure.funMap f (eOf i hi ∘ xs)) = y
          rw [he, (eOf i hi).symm_apply_apply])
  have hrel : ∀ {k : ℕ} (R : L.Relations k) (xs : Fin k → Fin m),
      {i : ℕ | @FirstOrder.Language.Structure.RelMap L (Fin m) (I i) _ R xs =
        @FirstOrder.Language.Structure.RelMap L (Fin m) Iu _ R xs} ∈ (u : Filter ℕ) := by
    intro k R xs
    have hrc : @FirstOrder.Language.Structure.RelMap L (Fin m) Iu _ R xs ↔
        {i : ℕ | FirstOrder.Language.Structure.RelMap R fun j =>
          if h : i ∈ s ∧ Nat.card (A i) = m then eOf i h (xs j)
          else Classical.arbitrary (A i)} ∈ (u : Filter ℕ) :=
      FirstOrder.Language.Ultraproduct.realize_formula_cast
        (FirstOrder.Language.Relations.formula R FirstOrder.Language.Term.var) _
    by_cases hR : @FirstOrder.Language.Structure.RelMap L (Fin m) Iu _ R xs
    · refine Filter.mem_of_superset (Filter.inter_mem hmu (hrc.1 hR)) fun i ⟨hi, hr⟩ => propext ?_
      have hIi : I i = pullStruct (L := L) (eOf i hi) := dif_pos hi
      have hxs : (fun j => if h : i ∈ s ∧ Nat.card (A i) = m then eOf i h (xs j)
          else Classical.arbitrary (A i)) = eOf i hi ∘ xs := funext fun _ => dif_pos hi
      change FirstOrder.Language.Structure.RelMap R _ at hr; rw [hxs] at hr
      exact (Iff.of_eq (congrArg (fun st : L.Structure (Fin m) =>
        @FirstOrder.Language.Structure.RelMap L (Fin m) st _ R xs) hIi)).trans
        ⟨fun _ => hR, fun _ => hr⟩
    · have hnc : {i : ℕ | ¬ FirstOrder.Language.Structure.RelMap R fun j =>
          if h : i ∈ s ∧ Nat.card (A i) = m then eOf i h (xs j)
          else Classical.arbitrary (A i)} ∈ (u : Filter ℕ) :=
        u.compl_notMem_iff.1 fun hc =>
          hR (hrc.2 (Filter.mem_of_superset hc fun _ h => Classical.not_not.1 h))
      refine Filter.mem_of_superset (Filter.inter_mem hmu hnc) fun i ⟨hi, hnr⟩ => propext ?_
      have hIi : I i = pullStruct (L := L) (eOf i hi) := dif_pos hi
      have hxs : (fun j => if h : i ∈ s ∧ Nat.card (A i) = m then eOf i h (xs j)
          else Classical.arbitrary (A i)) = eOf i hi ∘ xs := funext fun _ => dif_pos hi
      change ¬ FirstOrder.Language.Structure.RelMap R _ at hnr; rw [hxs] at hnr
      exact (Iff.of_eq (congrArg (fun st : L.Structure (Fin m) =>
        @FirstOrder.Language.Structure.RelMap L (Fin m) st _ R xs) hIi)).trans
        ⟨fun h => False.elim (hnr h), fun h => False.elim (hR h)⟩
  have htm : ∀ {l : ℕ} (t : L.Term (Fin l)),
      {i : ℕ | TermAgree (I i) Iu t} ∈ (u : Filter ℕ) := by
    intro l t; induction t with
    | var _ => exact Filter.univ_mem
    | func f ts ih =>
      exact Filter.inter_mem
        (Filter.mem_of_superset (Filter.eventually_all.2 fun xs => hfun f xs) fun _ h => funext h)
        (Filter.eventually_all.2 ih)
  have hfm : ∀ {ctx : List ℕ} {l : ℕ} (ψ : SOFormula L ctx l),
      {i : ℕ | FormAgree (I i) Iu ψ} ∈ (u : Filter ℕ) := by
    intro ctx l ψ; induction ψ with
    | falsum => exact Filter.univ_mem
    | equal t₁ t₂ => exact Filter.inter_mem (htm t₁) (htm t₂)
    | rel R ts =>
      exact Filter.inter_mem
        (Filter.mem_of_superset (Filter.eventually_all.2 fun xs => hrel R xs) fun _ h => funext h)
        (Filter.eventually_all.2 fun j => htm (ts j))
    | relVar _ ts => exact Filter.eventually_all.2 fun j => htm (ts j)
    | imp _ _ ih₁ ih₂ => exact Filter.inter_mem ih₁ ih₂
    | allFO _ ih => exact ih
    | allSO _ _ ih => exact ih
    | exSO _ _ ih => exact ih
  have hev : {i : ℕ | φ.Realize (A i) ↔ φ.Realize ((u : Filter ℕ).Product A)} ∈ u :=
    Filter.mem_of_superset (Filter.inter_mem hmu (hfm φ)) fun i ⟨hi, hag⟩ => by
      have h1 := (@sent_realize_eqv L (Fin m) (A i) (pullStruct (eOf i hi)) _
        (pullStructEquiv (eOf i hi)) φ).symm
      have hI : I i = pullStruct (eOf i hi) := dif_pos hi
      have h2 : @SOSentence.Realize L (Fin m) (pullStruct (eOf i hi)) φ ↔
          @SOSentence.Realize L (Fin m) Iu φ :=
        formAgree_realize (hI ▸ hag) (empEnv _) Fin.elim0
      have h3 := @sent_realize_eqv L (Fin m) _ Iu _ (pullStructEquiv eP) φ
      exact h1.symm.trans (h2.trans h3.symm)
  exact ⟨fun hP => Filter.mem_of_superset hev fun _ h => h.2 hP,
    fun hAu => let ⟨_, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hAu hev); h2.1 h1⟩

private theorem exists_ultrafilter_infinite_of_unbounded_card {A : ℕ → Type} [∀ i, Nonempty (A i)]
    {s : Set ℕ} (hunb : ∀ K : ℕ, {i : ℕ | i ∈ s ∧ K < Nat.card (A i)}.Infinite) :
    ∃ u : NonprincipalUltrafilter, s ∈ u.1 ∧ Infinite ((u.1 : Filter ℕ).Product A) := by
  let F : Filter ℕ := (⨅ K : ℕ, Filter.principal {i : ℕ | i ∈ s ∧ K < Nat.card (A i)}) ⊓
    Filter.cofinite
  have hne : F.NeBot := Filter.neBot_iff.2 fun hbot => by
    rcases Filter.mem_inf_iff.1 (Filter.empty_mem_iff_bot.2 hbot) with ⟨t₁, ht₁, t₂, ht₂, hdisj⟩
    have hmono : Antitone (fun K : ℕ => {i : ℕ | i ∈ s ∧ K < Nat.card (A i)}) :=
      fun _ _ hab _ ⟨his, hlt⟩ => ⟨his, lt_of_le_of_lt hab hlt⟩
    have hdir : Directed (· ≥ ·)
        (fun K : ℕ => Filter.principal {i : ℕ | i ∈ s ∧ K < Nat.card (A i)}) :=
      fun K₁ K₂ => ⟨max K₁ K₂, Filter.principal_mono.2 (hmono (Nat.le_max_left _ _)),
        Filter.principal_mono.2 (hmono (Nat.le_max_right _ _))⟩
    obtain ⟨K, hKt⟩ := (Filter.mem_iInf_of_directed hdir t₁).1 ht₁
    have hsub : {i : ℕ | i ∈ s ∧ K < Nat.card (A i)} ⊆ t₂ᶜ := fun i hi hit₂ =>
      Set.notMem_empty i ((Set.ext_iff.1 hdisj i).2 (Set.mem_inter (hKt hi) hit₂))
    exact hunb K ((Filter.mem_cofinite.1 ht₂).subset hsub)
  let u : Ultrafilter ℕ := Ultrafilter.of F
  have hle : (u : Filter ℕ) ≤ F := Ultrafilter.of_le F
  have hnp : ∀ i : ℕ, u ≠ pure i := (ultrafilter_nonp_iff u).2 (le_trans hle inf_le_right)
  have hmem : ∀ K : ℕ, {i : ℕ | i ∈ s ∧ K < Nat.card (A i)} ∈ u := fun K =>
    hle (Filter.mem_inf_of_left (Filter.mem_iInf_of_mem K (Filter.mem_principal_self _)))
  have hsu : s ∈ u := Filter.mem_of_superset (hmem 0) fun _ h => h.1
  classical
  let g (k : ℕ) : (u : Filter ℕ).Product A :=
    ((fun i => if hk : k < Nat.card (A i) then
      have _ : Finite (A i) :=
        Nat.finite_of_card_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt k.zero_le hk))
      (finEquivOfCard (X := A i) rfl).symm ⟨k, hk⟩
    else Classical.arbitrary (A i)) : (u : Filter ℕ).Product A)
  have hginj : Function.Injective g := fun k₁ k₂ heq => by
    obtain ⟨i, ⟨_, hmax⟩, hgi⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (hmem (max k₁ k₂)) (Quotient.exact heq))
    have h1 : k₁ < Nat.card (A i) := lt_of_le_of_lt (Nat.le_max_left _ _) hmax
    have h2 : k₂ < Nat.card (A i) := lt_of_le_of_lt (Nat.le_max_right _ _) hmax
    change (if hk : k₁ < Nat.card (A i) then _ else _) =
      (if hk : k₂ < Nat.card (A i) then _ else _) at hgi
    rw [dif_pos h1, dif_pos h2] at hgi
    have _ : Finite (A i) :=
      Nat.finite_of_card_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt k₁.zero_le h1))
    exact congrArg Fin.val ((finEquivOfCard (X := A i) rfl).symm.injective hgi)
  exact ⟨⟨u, hnp⟩, hsu, Infinite.of_injective g hginj⟩

private theorem bounded_factors_full_los {L : FirstOrder.Language.{u, v}} (A : ℕ → Type)
    [∀ i, L.Structure (A i)] [∀ i, Nonempty (A i)]
    (hfin : {i : ℕ | Infinite (A i)}.Finite) (K : ℕ)
    (hbd : {i : ℕ | K < Nat.card (A i)}.Finite) (φ : SOSentence L) :
    UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u} := by
  ext u
  change φ.Realize ((u : Filter ℕ).Product A) ↔ {i : ℕ | φ.Realize (A i)} ∈ u
  by_cases hpr : ∃ i : ℕ, u = pure i
  · obtain ⟨i, rfl⟩ := hpr
    exact (sent_realize_eqv (upPureEqv A i) φ).symm.trans Filter.mem_pure.symm
  · have hnp : ∀ i : ℕ, u ≠ pure i := fun i hi => hpr ⟨i, hi⟩
    have hgood : ({i : ℕ | Infinite (A i)} ∪ {i : ℕ | K < Nat.card (A i)})ᶜ ∈ u :=
      (ultrafilter_nonp_iff u).1 hnp
        (Filter.mem_cofinite.2 (by simpa only [compl_compl] using hfin.union hbd))
    exact bounded_mem_so_los A hgood (fun i hi =>
      ⟨not_infinite_iff_finite.1 fun h => hi (Or.inl h),
        not_lt.1 fun h => hi (Or.inr h)⟩) φ

/-- Finite-factor collapse: for any sequence of nonempty finite `L`-structures in any language `L`,
`Σ^1_1` L-clopenness on `βℕ`, essential boundedness of `Nat.card (A i)`, full second-order Los
transfer, and full second-order L-clopenness on `βℕ` are equivalent. -/
theorem finite_factors_collapse {L : FirstOrder.Language.{u, v}} (A : ℕ → Type)
    [∀ i, L.Structure (A i)] [∀ i, Nonempty (A i)] [hfin : ∀ i, Finite (A i)] :
    ((∀ φ : SOSentence L, φ.IsSigma1 1 → IsLClopen A φ) ↔
      (∃ K : ℕ, {i : ℕ | K < Nat.card (A i)}.Finite)) ∧
    ((∃ K : ℕ, {i : ℕ | K < Nat.card (A i)}.Finite) ↔
      (∀ φ : SOSentence L,
        UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u})) ∧
    ((∀ φ : SOSentence L,
        UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u}) ↔
      (∀ φ : SOSentence L, IsLClopen A φ)) := by
  have h12 : (∀ φ : SOSentence L, φ.IsSigma1 1 → IsLClopen A φ) →
      ∃ K : ℕ, {i : ℕ | K < Nat.card (A i)}.Finite := fun hcl => by
    obtain ⟨s, hs⟩ := (ultrafilter_isClopen_iff _).1 (hcl (phiInf L) (phiInf_meta L).1)
    have hiff : ∀ u : Ultrafilter ℕ, Infinite ((u : Filter ℕ).Product A) ↔ s ∈ u := fun u =>
      (phiInf_realize (L := L) _).symm.trans (Set.ext_iff.1 hs u)
    have hsemp : ∀ i : ℕ, i ∉ s := fun i his => by
      have hinfP : Infinite (((pure i : Ultrafilter ℕ) : Filter ℕ).Product A) :=
        (hiff (pure i)).2 his
      let _ := hinfP
      let _ : Infinite (A i) := Infinite.of_injective
        (fun x => (upPureEqv (L := L) A i) x)
        (upPureEqv (L := L) A i).injective
      exact not_finite (A i)
    by_contra hno
    have hunb : ∀ K : ℕ, {i : ℕ | i ∈ (Set.univ : Set ℕ) ∧ K < Nat.card (A i)}.Infinite :=
      fun K hF => hno ⟨K, hF.subset fun i hi => ⟨trivial, hi⟩⟩
    obtain ⟨u, _, hinfU⟩ := exists_ultrafilter_infinite_of_unbounded_card (A := A) hunb
    obtain ⟨i, his⟩ := Filter.nonempty_of_mem ((hiff u.1).1 hinfU)
    exact hsemp i his
  have h23 : (∃ K : ℕ, {i : ℕ | K < Nat.card (A i)}.Finite) →
      ∀ φ : SOSentence L,
        UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u} := by
    rintro ⟨K, hK⟩ φ
    have hnoInf : {i : ℕ | Infinite (A i)}.Finite :=
      Set.finite_empty.subset fun i (hi : Infinite (A i)) =>
        let _ := hfin i; not_finite (A i)
    exact bounded_factors_full_los A hnoInf K hK φ
  have h34 : (∀ φ : SOSentence L,
        UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u}) →
      ∀ φ : SOSentence L, IsLClopen A φ := fun hlos φ => by
    rw [IsLClopen, hlos φ]; exact basic_isClopen _
  have h41 : (∀ φ : SOSentence L, IsLClopen A φ) →
      ∀ φ : SOSentence L, φ.IsSigma1 1 → IsLClopen A φ := fun h φ _ => h φ
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩,
    ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩⟩

/-- **Countable-Factor Collapse (`n ≥ 2`)**: for every first-order language `L` and every sequence
`A : ℕ → Type` of nonempty countable `L`-structures, L-clopenness of the prenex `Σ^1_2` fragment on
`βℕ` forces `{i | Infinite (A i)}` to be finite, the remaining finite sizes to be eventually
bounded, full second-order Los transfer, and L-clopenness of every second-order sentence. Hence no
countable-factor witness can separate `Σ^1_n` from `Σ^1_{n+1}` for any `n ≥ 2`, showing that
`countable_witness_rank_one` is sharp. -/
theorem countable_factors_collapse {L : FirstOrder.Language.{u, v}} (A : ℕ → Type)
    [∀ i, L.Structure (A i)] [∀ i, Nonempty (A i)] [∀ i, Countable (A i)] :
    ((∀ φ : SOSentence L, φ.IsSigma1 2 → IsLClopen A φ) ↔
      ({i : ℕ | Infinite (A i)}.Finite ∧ ∃ K : ℕ, {i : ℕ | K < Nat.card (A i)}.Finite)) ∧
    (({i : ℕ | Infinite (A i)}.Finite ∧ ∃ K : ℕ, {i : ℕ | K < Nat.card (A i)}.Finite) ↔
      (∀ φ : SOSentence L,
        UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u})) ∧
    ((∀ φ : SOSentence L,
        UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u}) ↔
      (∀ φ : SOSentence L, IsLClopen A φ)) := by
  have h12 : (∀ φ : SOSentence L, φ.IsSigma1 2 → IsLClopen A φ) →
      {i : ℕ | Infinite (A i)}.Finite ∧ ∃ K : ℕ, {i : ℕ | K < Nat.card (A i)}.Finite :=
    fun hcl => by
      obtain ⟨s, hs⟩ :=
        (ultrafilter_isClopen_iff _).1 (hcl (phiUncountable L) (phiUncountable_meta L).1)
      have hsIff : ∀ u : Ultrafilter ℕ,
          ¬ Countable ((u : Filter ℕ).Product A) ↔ s ∈ u := fun u =>
        (phiUncountable_realize (L := L) _).symm.trans (Set.ext_iff.1 hs u)
      have hsemp : ∀ i : ℕ, i ∉ s := fun i his =>
        (hsIff (pure i)).2 his
          (Function.Surjective.countable (upPureEqv (L := L) A i).symm.surjective)
      have hinfFin : {i : ℕ | Infinite (A i)}.Finite := by
        by_contra hinfSet
        obtain ⟨u, hiu⟩ := exists_nonp_of_inf hinfSet
        have hnc : ¬ Countable ((u.1 : Filter ℕ).Product A) :=
          not_cnt_of_two_pow
            (two_pow_le_up (u := u) hiu fun _ h => Or.inl h)
        obtain ⟨i, his⟩ := Filter.nonempty_of_mem ((hsIff u.1).1 hnc)
        exact hsemp i his
      have hphi2 : (phiInf L).IsSigma1 2 := (isSigma1_pi1_succ 1).1 _ (phiInf_meta L).1
      obtain ⟨t, ht⟩ := (ultrafilter_isClopen_iff _).1 (hcl (phiInf L) hphi2)
      have htIff : ∀ u : Ultrafilter ℕ, Infinite ((u : Filter ℕ).Product A) ↔ t ∈ u := fun u =>
        (phiInf_realize (L := L) _).symm.trans (Set.ext_iff.1 ht u)
      have htSub : t ⊆ {i : ℕ | Infinite (A i)} := fun i hit =>
        let _ : Infinite (((pure i : Ultrafilter ℕ) : Filter ℕ).Product A) :=
          (htIff (pure i)).2 hit
        Infinite.of_injective (fun x => (upPureEqv (L := L) A i) x)
          (upPureEqv (L := L) A i).injective
      have htFin : t.Finite := hinfFin.subset htSub
      have hK : ∃ K : ℕ, {i : ℕ | K < Nat.card (A i)}.Finite := by
        by_contra hno
        have hunb : ∀ K : ℕ, {i : ℕ | i ∈ (Set.univ : Set ℕ) ∧ K < Nat.card (A i)}.Infinite :=
          fun K hF => hno ⟨K, hF.subset fun i hi => ⟨trivial, hi⟩⟩
        obtain ⟨u, _, hinfU⟩ := exists_ultrafilter_infinite_of_unbounded_card (A := A) hunb
        have htu : t ∈ u.1 := (htIff u.1).1 hinfU
        have htcu : tᶜ ∈ u.1 :=
          (ultrafilter_nonp_iff u.1).1 u.2 (Filter.mem_cofinite.2
            (by simpa only [compl_compl] using htFin))
        obtain ⟨i, hi1, hi2⟩ := Filter.nonempty_of_mem (Filter.inter_mem htu htcu)
        exact hi2 hi1
      exact ⟨hinfFin, hK⟩
  have h23 : ({i : ℕ | Infinite (A i)}.Finite ∧ ∃ K : ℕ, {i : ℕ | K < Nat.card (A i)}.Finite) →
      ∀ φ : SOSentence L,
        UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u} := by
    rintro ⟨hI, K, hK⟩ φ; exact bounded_factors_full_los A hI K hK φ
  have h34 : (∀ φ : SOSentence L,
        UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u}) →
      ∀ φ : SOSentence L, IsLClopen A φ := fun hlos φ => by
    rw [IsLClopen, hlos φ]; exact basic_isClopen _
  have h41 : (∀ φ : SOSentence L, IsLClopen A φ) →
      ∀ φ : SOSentence L, φ.IsSigma1 2 → IsLClopen A φ := fun h φ _ => h φ
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩,
    ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩⟩

/-- **Nonprincipal Pure-Set Collapse up to Continuum (`n ≥ 1`)**: on `βℕ \ ℕ`, for every sequence
`A : ℕ → Type` of nonempty empty-language structures whose factors are each finite, countably
infinite, or of cardinality `2^{ℵ₀}`, nonprincipal L-clopenness of `Σ^1_1` already forces EVERY
second-order sentence to be nonprincipally L-clopen (every nonprincipal ultraproduct is either
boundedly finite or of constant cardinality `2^{ℵ₀}`). Thus no finite-, countable-, or
continuum-sized pure-set sequence can separate `Σ^1_n` from `Σ^1_{n+1}` on `βℕ \ ℕ` for `n ≥ 1`. -/
theorem continuum_pure_set_collapse_nonprincipal (A : ℕ → Type)
    [∀ i, FirstOrder.Language.empty.Structure (A i)] [∀ i, Nonempty (A i)]
    (hsize : ∀ i : ℕ, Cardinal.mk (A i) ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0) :
    (∀ φ : SOSentence FirstOrder.Language.empty, φ.IsSigma1 1 → IsLClopenNonprincipal A φ) ↔
      (∀ φ : SOSentence FirstOrder.Language.empty, IsLClopenNonprincipal A φ) := by
  refine ⟨fun hcl φ => ?_, fun h φ _ => h φ⟩
  obtain ⟨s, hs⟩ := (nonprincipal_isClopen_iff _).1
    (hcl (phiInf FirstOrder.Language.empty) (phiInf_meta _).1)
  have hsIff : ∀ u : NonprincipalUltrafilter,
      Infinite ((u.1 : Filter ℕ).Product A) ↔ s ∈ u.1 := fun u =>
    (phiInf_realize (L := FirstOrder.Language.empty) _).symm.trans (Set.ext_iff.1 hs u)
  have hscInfFin : {i : ℕ | i ∈ sᶜ ∧ Infinite (A i)}.Finite := by
    by_contra hI
    obtain ⟨u, hu⟩ := exists_nonp_of_inf hI
    have hinfU : Infinite ((u.1 : Filter ℕ).Product A) :=
      not_finite_iff_infinite.1 fun hfP =>
        not_cnt_of_two_pow
          (two_pow_le_up (u := u) hu fun _ h => Or.inl h.2)
          (@Finite.to_countable _ hfP)
    have hsu : s ∈ u.1 := (hsIff u).1 hinfU
    obtain ⟨i, ⟨hn, _⟩, hsi⟩ := Filter.nonempty_of_mem (Filter.inter_mem hu hsu)
    exact hn hsi
  have hscBound : ∃ K : ℕ, {i : ℕ | i ∈ sᶜ ∧ K < Nat.card (A i)}.Finite := by
    by_contra hno
    have hunb : ∀ K : ℕ, {i : ℕ | i ∈ sᶜ ∧ K < Nat.card (A i)}.Infinite :=
      fun K hF => hno ⟨K, hF⟩
    obtain ⟨u, hscu, hinfU⟩ := exists_ultrafilter_infinite_of_unbounded_card (A := A) hunb
    obtain ⟨i, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hscu ((hsIff u).1 hinfU))
    exact h1 h2
  obtain ⟨K, hKfin⟩ := hscBound
  have hscGood : {i : ℕ | i ∈ sᶜ → Finite (A i) ∧ Nat.card (A i) ≤ K} ∈ Filter.cofinite :=
    Filter.mem_cofinite.2 ((hscInfFin.union hKfin).subset fun i hi => by
      have hsc : i ∈ sᶜ := Classical.byContradiction fun hn => hi fun h => False.elim (hn h)
      have hnot : ¬ (Finite (A i) ∧ Nat.card (A i) ≤ K) := fun h => hi fun _ => h
      by_cases hfi : Finite (A i)
      · exact Or.inr ⟨hsc, Nat.lt_of_not_ge fun hle => hnot ⟨hfi, hle⟩⟩
      · exact Or.inl ⟨hsc, not_finite_iff_infinite.1 hfi⟩)
  have hsSmallFin : ∀ M : ℕ, {i : ℕ | i ∈ s ∧ Finite (A i) ∧ Nat.card (A i) ≤ M}.Finite :=
    fun M => by
      by_contra hI
      obtain ⟨u, hu⟩ := exists_nonp_of_inf hI
      have hcov : {i : ℕ | i ∈ s ∧ Finite (A i) ∧ Nat.card (A i) ≤ M} ⊆
          ⋃ m ∈ Finset.range (M + 1), {i : ℕ | Nat.card (A i) = m} := fun _ h =>
        Set.mem_iUnion₂.2 ⟨Nat.card (A _), Finset.mem_range.2 (Nat.lt_succ_of_le h.2.2), rfl⟩
      obtain ⟨m, _, hmu⟩ := (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).1
        (Filter.mem_of_superset hu hcov)
      have hboth := Filter.inter_mem hu hmu
      obtain ⟨i₀, ⟨_, hf₀, _⟩, hm₀⟩ := Filter.nonempty_of_mem hboth
      have hmpos : 0 < m := hm₀ ▸ @Nat.card_pos (A i₀) _ hf₀
      let _ : Finite ((u.1 : Filter ℕ).Product A) :=
        up_fin_of_const (k := m - 1) hboth fun i ⟨⟨_, hfi, _⟩, hmi⟩ =>
          let _ := hfi
          ⟨finEquivOfCard (hmi.trans (Nat.sub_add_cancel hmpos).symm)⟩
      let _ : Infinite ((u.1 : Filter ℕ).Product A) :=
        (hsIff u).2 (Filter.mem_of_superset hu fun _ h => h.1)
      exact not_finite ((u.1 : Filter ℕ).Product A)
  have hsCard : ∀ u : NonprincipalUltrafilter, s ∈ u.1 →
      Nonempty (((u.1 : Filter ℕ).Product A) ≃ Set ℕ) := fun u hsu => by
    have hupp : Cardinal.mk ((u.1 : Filter ℕ).Product A) ≤
        (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
      have h1 : Cardinal.mk ((u.1 : Filter ℕ).Product A) ≤ Cardinal.mk (∀ i, A i) :=
        Cardinal.mk_le_of_injective (f := Quotient.out) Quotient.out_injective
      have h2 : Cardinal.mk (∀ i, A i) ≤
          ((2 : Cardinal.{0}) ^ Cardinal.aleph0) ^ Cardinal.aleph0 := by
        rw [Cardinal.mk_pi]
        have hp := Cardinal.prod_le_prod (fun i => Cardinal.mk (A i))
          (fun _ => (2 : Cardinal.{0}) ^ Cardinal.aleph0) hsize
        simpa only [Cardinal.prod_const', Cardinal.mk_nat] using hp
      rw [← Cardinal.power_mul, Cardinal.mul_eq_self le_rfl] at h2
      exact le_trans h1 h2
    have hlow : (2 : Cardinal.{0}) ^ Cardinal.aleph0 ≤
        Cardinal.mk ((u.1 : Filter ℕ).Product A) := by
      classical
      let enc (g : ℕ → Bool) : (u.1 : Filter ℕ).Product A :=
        ((fun i : ℕ =>
          if hi : Infinite (A i) then
            (@Infinite.natEmbedding (A i) hi) (bitCode (bLen i) g)
          else
            have _ : Finite (A i) := not_infinite_iff_finite.1 hi
            let k := bLen (Nat.card (A i) - 1)
            have hpos : 0 < Nat.card (A i) := Nat.card_pos
            have hlt : bitCode k g < Nat.card (A i) :=
              lt_of_lt_of_le (bitCode_lt k g) (by
                have hp := bLen_pow (Nat.card (A i) - 1)
                rwa [Nat.sub_add_cancel hpos] at hp)
            (finEquivOfCard (X := A i) rfl).symm ⟨bitCode k g, hlt⟩) :
          (u.1 : Filter ℕ).Product A)
      have hencInj : Function.Injective enc := fun g₁ g₂ heq => by
        funext r
        have hc1 : {i : ℕ | 2 ^ (r + 1) ≤ i + 1} ∈ u.1 :=
          (ultrafilter_nonp_iff u.1).1 u.2
            (Filter.mem_cofinite.2 ((Set.finite_le_nat (2 ^ (r + 1))).subset fun i hi =>
              Nat.le_of_succ_le (Nat.le_of_lt (Nat.lt_of_not_ge hi))))
        have hc2 : {i : ℕ | i ∈ s ∧ Finite (A i) ∧ Nat.card (A i) ≤ 2 ^ (r + 1)}ᶜ ∈ u.1 :=
          (ultrafilter_nonp_iff u.1).1 u.2
            (Filter.mem_cofinite.2 (by simpa only [compl_compl] using hsSmallFin (2 ^ (r + 1))))
        obtain ⟨i, ⟨⟨hsi, hi1⟩, hi2⟩, hgi⟩ := Filter.nonempty_of_mem
          (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hsu hc1) hc2)
            (Quotient.exact heq))
        by_cases hinfI : Infinite (A i)
        · change (if hi : Infinite (A i) then _ else _) =
            (if hi : Infinite (A i) then _ else _) at hgi
          rw [dif_pos hinfI, dif_pos hinfI] at hgi
          exact bitCode_inj (bLen i) g₁ g₂ ((@Infinite.natEmbedding (A i) hinfI).injective hgi)
            r (lt_of_lt_of_le (Nat.lt_succ_self r) (bLen_mono (r + 1) i hi1))
        · have hfi : Finite (A i) := not_infinite_iff_finite.1 hinfI
          have hgt : 2 ^ (r + 1) < Nat.card (A i) :=
            Nat.lt_of_not_ge fun hle => hi2 ⟨hsi, hfi, hle⟩
          change (if hi : Infinite (A i) then _ else _) =
            (if hi : Infinite (A i) then _ else _) at hgi
          rw [dif_neg hinfI, dif_neg hinfI] at hgi
          have hcode : bitCode (bLen (Nat.card (A i) - 1)) g₁ =
              bitCode (bLen (Nat.card (A i) - 1)) g₂ :=
            congrArg Fin.val ((finEquivOfCard (X := A i) rfl).symm.injective hgi)
          have hrl : r + 1 ≤ bLen (Nat.card (A i) - 1) :=
            bLen_mono (r + 1) (Nat.card (A i) - 1) (by omega)
          exact bitCode_inj _ g₁ g₂ hcode r (lt_of_lt_of_le (Nat.lt_succ_self r) hrl)
      have hle := Cardinal.mk_le_of_injective hencInj
      simpa only [Cardinal.mk_arrow, Cardinal.mk_fintype, Fintype.card_bool, Nat.cast_ofNat,
        Cardinal.mk_nat, Cardinal.lift_id] using hle
    exact Cardinal.eq.1 ((le_antisymm hupp hlow).trans
      (by rw [Cardinal.mk_set, Cardinal.mk_nat]))
  let instSet : FirstOrder.Language.empty.Structure (Set ℕ) := emptyStruct (Set ℕ)
  classical
  let w : Set ℕ :=
    (sᶜ ∩ {i : ℕ | φ.Realize (A i)}) ∪
      (if @SOSentence.Realize FirstOrder.Language.empty (Set ℕ) instSet φ then s else ∅)
  have heq : NonprincipalTruthSet A φ = {u : NonprincipalUltrafilter | w ∈ u.1} := by
    ext u
    change φ.Realize ((u.1 : Filter ℕ).Product A) ↔ w ∈ u.1
    rcases u.1.mem_or_compl_mem s with hsu | hscu
    · obtain ⟨e⟩ := hsCard u hsu
      let eL : FirstOrder.Language.empty.Equiv ((u.1 : Filter ℕ).Product A) (Set ℕ) :=
        @FirstOrder.Language.Equiv.mk FirstOrder.Language.empty _ (Set ℕ) _ instSet e
          (fun f => Empty.elim f) (fun r => Empty.elim r)
      have hiff := @sent_realize_eqv FirstOrder.Language.empty _ (Set ℕ) _ instSet eL φ
      refine hiff.symm.trans ⟨fun hP => Filter.mem_of_superset hsu fun i hi =>
          (Or.inr (show i ∈ if _ then s else ∅ by rw [if_pos hP]; exact hi) : i ∈ w),
        fun hwu => ?_⟩
      by_contra hnP
      obtain ⟨i, his, hwi⟩ := Filter.nonempty_of_mem (Filter.inter_mem hsu hwu)
      rcases hwi with ⟨hn, _⟩ | hr
      · exact hn his
      · rw [if_neg hnP] at hr; exact hr
    · have hgu : {i : ℕ | i ∈ sᶜ ∧ Finite (A i) ∧ Nat.card (A i) ≤ K} ∈ u.1 :=
        Filter.mem_of_superset
          (Filter.inter_mem hscu ((ultrafilter_nonp_iff u.1).1 u.2 hscGood))
          fun i ⟨h1, h2⟩ => ⟨h1, h2 h1⟩
      refine (bounded_mem_so_los A hgu (fun _ h => h.2) φ).trans ?_
      exact ⟨fun h1 => Filter.mem_of_superset (Filter.inter_mem hscu h1) fun i hi => Or.inl hi,
        fun hwu => Filter.mem_of_superset (Filter.inter_mem hscu hwu) fun i ⟨h1, h2⟩ => by
          rcases h2 with ⟨_, hr⟩ | hr
          · exact hr
          · by_cases hP : @SOSentence.Realize FirstOrder.Language.empty (Set ℕ) instSet φ
            · rw [if_pos hP] at hr; exact False.elim (h1 hr)
            · rw [if_neg hP] at hr; exact False.elim hr⟩
  rw [IsLClopenNonprincipal, heq]
  exact basic_nonprincipal_isClopen w

end Mathoverflow496557

end
