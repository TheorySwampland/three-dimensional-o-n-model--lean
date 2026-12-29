module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-! # Finite rules for replacing one insertion by magnetic pairs

A rule lists finitely many pairs of spin components with opposite
displacements. The current uses two pairs and the stress tensor uses
twelve. Only the common limit matters for the Ward identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter Function
open scoped Topology ContDiff


variable {ι : Type} [Fintype ι] {Δ Bj Bt : ℝ} {P : Current.Mixed}
  {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed} {n : ℕ}

/-- Two points at opposite displacements replace the first point. -/
def spread (u : Point 2) (x : Config 2 (n+1)) : Config 2 (n+2) :=
  Fin.cons (x 0 + u) (Fin.cons (x 0 - u) (Fin.tail x))

/-- Finitely many magnetic pairs with a common amplitude. -/
structure Rule (ι : Type) where
  /-- Common factor at a given half-width. -/
  amplitude : ℝ → ℝ
  /-- Coefficient of a pair. -/
  weight : ι → ℝ
  /-- Component at the positive end. -/
  first : ι → Fin 2
  /-- Component at the negative end. -/
  second : ι → Fin 2
  /-- Direction from the center to the positive end. -/
  direction : ι → Point 2
  /-- The two ends are different. -/
  nonzero : ∀ i, direction i ≠ 0

/-- Put the two components of a pair before the other labels. -/
def Rule.word (R : Rule ι) (i : ι) (l : Fin n → Label) : Fin (n+2) → Label :=
  Fin.cons (spin (R.first i)) (Fin.cons (spin (R.second i)) l)

/-- The weighted sum over all pairs at half-width h. -/
def Rule.value (R : Rule ι) (G : Mixed) (h : ℝ) (l : Fin n → Label)
    (x : Config 2 (n+1)) : ℝ :=
  R.amplitude h * ∑ i, R.weight i * G (n+2) (R.word i l) (spread (h • R.direction i) x)

/-- The pairs converge to the insertion s against all other labels,
with all position derivatives and uniformly on compact sets. -/
def Rule.Splits (R : Rule ι) (G : Mixed) (s : Label) : Prop :=
  ∀ n (l : Fin n → Label) (I : List (Fin (n+1) × Fin 3)) (A : Set (Config 2 (n+1))),
    IsCompact A → (∀ x ∈ A, Injective x) →
      TendstoUniformlyOn (fun h => partialDerivatives I (R.value G h l))
        (partialDerivatives I (G (n+1) (Fin.cons s l))) (𝓝[>] 0) A

/-- The antisymmetric pair of the current. -/
def pairRule (Δ B : ℝ) (v : Point 2) (hv : v ≠ 0) : Rule Bool where
  amplitude h := (2*h)^(2*Δ-2) / (8*Real.pi*B)
  weight b := if b then 1 else -1
  first b := if b then 0 else 1
  second b := if b then 1 else 0
  direction _ := -v
  nonzero _ := neg_ne_zero.mpr hv

/-- The six symmetric pairs of the stress tensor, for both components. -/
def tensorRule (Δ B : ℝ) (A : Stress.Tensor) : Rule ((Fin 3 × Bool) × Fin 2) where
  amplitude h := (-(3*Δ) / (8*Real.pi*B)) * ((2*h)^(2*Δ-3) / 2)
  weight p := Stress.weight A p.1.1 p.1.2
  first p := p.2
  second p := p.2
  direction p := Stress.faceDirection p.1.1 p.1.2
  nonzero p := Stress.faceDirection_ne_zero p.1.1 p.1.2

theorem pairRule_value (B h : ℝ) {v : Point 2} (hv : v ≠ 0) (l : Fin n → Label) :
    (pairRule Δ B v hv).value G h l = splitPair G Δ B h v l := by
  funext x
  simp only [Rule.value, pairRule, Fintype.sum_bool, Rule.word, spread, splitPair, smul_neg,
    sub_neg_eq_add, ← sub_eq_add_neg, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul]

theorem tensorRule_value (B h : ℝ) (A : Stress.Tensor) (l : Fin n → Label) :
    (tensorRule Δ B A).value G h l = splitTensor G Δ B h A l := by
  funext x
  simp only [Rule.value, tensorRule, Fintype.sum_prod_type, Rule.word, spread, splitTensor,
    Finset.mul_sum]

/-- Derivatives at a separated configuration depend only on the values
at separated configurations. -/
theorem partialDerivatives_congr {F H : Config 2 n → ℝ}
    (h : ∀ x : Config 2 n, Injective x → F x = H x) (I : List (Fin n × Fin 3)) :
    ∀ x : Config 2 n, Injective x → partialDerivatives I F x = partialDerivatives I H x := by
  induction I with
  | nil => exact h
  | cons p I ih =>
    intro x hx
    have he : partialDerivatives I F =ᶠ[𝓝 x] partialDerivatives I H := by
      filter_upwards [(Stress.Fixed.Construction.isOpen_injective_config n).mem_nhds hx]
        with y hy using ih y hy
    exact congrArg (fun L : Config 2 n →L[ℝ] ℝ => L (Pi.single p.1 (Pi.single p.2 1)))
      he.fderiv_eq

/-- A unit current is resolved by its antisymmetric pair. -/
theorem pair_splits (hs : IsSplit Δ Bj Bt P Q G) {v : Point 2} (hv : radius v = 1)
    (h₀ : v ≠ 0) : (pairRule Δ Bj v h₀).Splits G (axial v) := by
  intro n l I A hA hi
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hs.pair n l I A hA hi ε hε] with h hh x hx
  rw [pairRule_value, dist_comm, Real.dist_eq]
  exact hh v hv x hx

/-- The labels of a tensor and of its symmetric part give the same word. -/
theorem symmetric_head (hs : IsSplit Δ Bj Bt P Q G) (A : Frame 2) (l : Fin n → Label)
    {x : Config 2 (n+1)} (hx : Injective x) :
    G (n+1) (Fin.cons (.inr (Stress.Splitting.symmetricPart A)) l) x =
      G (n+1) (Fin.cons (.inr A) l) x := by
  have hl := hs.tensorLinear (n+1) (Fin.cons (.inr A) l) x hx 0
  have ht := (hs.tensorReduced (n+1) (Fin.cons (.inr A) l) x hx 0).1 A
  simp only [Fin.update_cons_zero] at hl ht
  rw [Stress.Splitting.symmetricPart, hl.map_smul, hl.map_add, ht, smul_eq_mul]
  ring

/-- Every stress polarization is resolved by the pairs of its symmetric part. -/
theorem tensor_splits (hs : IsSplit Δ Bj Bt P Q G) (A : Frame 2) :
    (tensorRule Δ Bt (Stress.Splitting.symmetricPart A)).Splits G (.inr A) := by
  intro n l I L hL hi
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hs.quad n l _ (Stress.Splitting.symmetricPart_symm A) I L hL hi ε hε]
    with h hh x hx
  rw [tensorRule_value, dist_comm, Real.dist_eq,
    ← partialDerivatives_congr (fun y hy => symmetric_head hs A l hy) I x (hi x hx)]
  exact hh x hx

/-- For small width the pair stays away from every other insertion. -/
theorem spread_eventually {x : Config 2 (n+1)} (hx : Injective x) {u : Point 2} (hu : u ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Injective (spread (h • u) x) := by
  obtain ⟨hxy, hy⟩ := Fin.cons_injective_iff.mp ((Fin.cons_self_tail x).symm ▸ hx)
  have ho : (Set.range (Fin.tail x))ᶜ ∈ 𝓝 (x 0) :=
    (Set.finite_range _).isClosed.isOpen_compl.mem_nhds hxy
  have ht : Tendsto (fun h : ℝ => h • u) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul] using h0.smul_const u
  have hp := ht.const_add (x 0)
  have hm := ht.const_sub (x 0)
  rw [add_zero] at hp
  rw [sub_zero] at hm
  filter_upwards [self_mem_nhdsWithin, hp ho, hm ho] with h hh ha hb
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨hb, hy⟩⟩
  rintro ⟨i, hi⟩
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, sub_eq_add_neg] at hi
    exact smul_ne_zero (show 0 < h from hh).ne' hu (neg_eq_self.mp (add_left_cancel hi))
  | succ j =>
    rw [Fin.cons_succ] at hi
    exact ha ⟨j, hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved
end
