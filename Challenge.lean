module

public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Compactification.StoneCech

@[expose] public section

namespace Mathoverflow496557

universe u v w w'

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

theorem firstOrder_isLClopen {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] [∀ i, Nonempty (A i)] (φ : SOSentence L) (hφ : φ.IsSigma1 0) :
    UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u} ∧
      IsLClopen A φ ∧ IsLClopenNonprincipal A φ := by
  sorry

theorem subsingleton_isLClopen {L : FirstOrder.Language.{u, v}} (A : ℕ → Type w)
    [∀ i, L.Structure (A i)] [∀ i, Nonempty (A i)] [∀ i, Subsingleton (A i)]
    (φ : SOSentence L) :
    UltraproductTruthSet A φ = {u : Ultrafilter ℕ | {i : ℕ | φ.Realize (A i)} ∈ u} ∧
      IsLClopen A φ ∧ IsLClopenNonprincipal A φ := by
  sorry

theorem finiteLinearOrder_wellOrder_separation :
    ∃ (A : ℕ → Type) (_ : ∀ i, BinaryRelLanguage.Structure (A i)) (_ : ∀ i, Nonempty (A i))
      (ψ : SOSentence BinaryRelLanguage),
      ψ.IsPi1 1 ∧ ψ.HasPosArities ∧ IsLClopenNonprincipal A ψ ∧ ¬ IsLClopen A ψ := by
  sorry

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
  sorry

theorem mathoverflow_496557 (n : ℕ) :
    ∃ (L : FirstOrder.Language.{0, 0}) (A : ℕ → Type) (_ : ∀ i, L.Structure (A i))
      (_ : ∀ i, Nonempty (A i)),
      (∀ φ : SOSentence L, φ.IsSigma1 n → IsLClopen A φ) ∧
      (∃ ψ : SOSentence L, ψ.IsSigma1 (n + 1) ∧ ¬ IsLClopen A ψ) := by
  sorry

theorem mathoverflow_496557_nonprincipal (n : ℕ) :
    ∃ (L : FirstOrder.Language.{0, 0}) (A : ℕ → Type) (_ : ∀ i, L.Structure (A i))
      (_ : ∀ i, Nonempty (A i)),
      (∀ φ : SOSentence L, φ.IsSigma1 n → IsLClopenNonprincipal A φ) ∧
      (∃ ψ : SOSentence L, ψ.IsSigma1 (n + 1) ∧ ¬ IsLClopenNonprincipal A ψ) := by
  sorry

theorem principal_vs_nonprincipal_all_levels (L : FirstOrder.Language.{u, v}) (n : ℕ) :
    ∃ (A : ℕ → Type) (_ : ∀ i, L.Structure (A i)) (_ : ∀ i, Nonempty (A i)),
      (∀ φ : SOSentence L, IsBoolGenSigma1 n φ → IsLClopen A φ) ∧
      (∃ ψ : SOSentence L, ψ.IsSigma1 (n + 1) ∧ ψ.HasPosArities ∧ ψ.IsPureEquality ∧
        ¬ IsLClopen A ψ) ∧
      (∀ φ : SOSentence L, IsLClopenNonprincipal A φ) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem continuum_pure_set_collapse_nonprincipal (A : ℕ → Type)
    [∀ i, FirstOrder.Language.empty.Structure (A i)] [∀ i, Nonempty (A i)]
    (hsize : ∀ i : ℕ, Cardinal.mk (A i) ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0) :
    (∀ φ : SOSentence FirstOrder.Language.empty, φ.IsSigma1 1 → IsLClopenNonprincipal A φ) ↔
      (∀ φ : SOSentence FirstOrder.Language.empty, IsLClopenNonprincipal A φ) := by
  sorry

end Mathoverflow496557

end
