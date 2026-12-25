module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Chain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Graph

/-! The partition function of the amplitudes at `r = sqrt q` is the weight of the table
`q` of the squared radii times `∏ x, r x`, traceaxis/active.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open Filter MeasureTheory
open FixedCenter.Large.Wick Stiffness.Predict
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.NonGaussian
open _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
  (Inside jacobian half)
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {N : ℕ+}

/-- The coupling matrix of a graph. -/
def matrix (g : Bridge.Graph V E) (a c : V) : ℝ := 2 * g.jump a c

omit [Fintype V] in
theorem matrix_symm (g : Bridge.Graph V E) (a c : V) : matrix g a c = matrix g c a := by
  rw [matrix, matrix, Bridge.Prediction.jump_symm]

omit [Fintype V] in
theorem matrix_nonneg (g : Bridge.Graph V E) (a c : V) : 0 ≤ matrix g a c :=
  mul_nonneg zero_le_two (g.jump_nonneg a c)

theorem matrix_sum (g : Bridge.Graph V E) {F : V → V → ℝ} (hF : ∀ a c, F a c = F c a) :
    (∑ a, ∑ c, matrix g a c * F a c) / 2 = ∑ e, g.coupling e * F (g.left e) (g.right e) := by
  have h1 (a c : V) : matrix g a c * F a c = ∑ e,
      ((if g.left e = a ∧ g.right e = c then g.coupling e * F (g.left e) (g.right e) else 0) +
        if g.right e = a ∧ g.left e = c then g.coupling e * F (g.left e) (g.right e) else 0) := by
    rw [matrix, Bridge.Prediction.jump_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_add, add_mul]
    congr 1
    · split_ifs with h
      · rw [h.1, h.2]; ring
      · simp
    · split_ifs with h
      · rw [h.1, h.2, hF a c]; ring
      · simp
  simp only [h1]
  have h2 (e : E) (x y : V) (v : ℝ) : ∑ a, ∑ c, (if x = a ∧ y = c then v else 0) = v := by
    rw [Finset.sum_eq_single x (fun a _ ha => by simp [Ne.symm ha]) (by simp),
      Finset.sum_eq_single y (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
  have h3 : ∑ a, ∑ c, ∑ e,
      ((if g.left e = a ∧ g.right e = c then g.coupling e * F (g.left e) (g.right e) else 0) +
        if g.right e = a ∧ g.left e = c then g.coupling e * F (g.left e) (g.right e) else 0) =
      ∑ e, ∑ a, ∑ c,
        ((if g.left e = a ∧ g.right e = c then g.coupling e * F (g.left e) (g.right e) else 0) +
          if g.right e = a ∧ g.left e = c then g.coupling e * F (g.left e) (g.right e) else 0) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact Finset.sum_comm
  rw [h3, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.sum_add_distrib, h2 e]
  ring

/-- The window cut to its sites. -/
def cutoff (S : Finset V) (f : V → ℝ) (x : V) : ℝ := if x ∈ S then f x else 0

/-- The field `t * sqrt 2` along the window, for the amplitudes. -/
def source (i : Fin N) (S : Finset V) (f : V → ℝ) (t : ℝ) : V → SpinSpace N :=
  field (EuclideanSpace.single i 1) (cutoff S f) (t * √2)

theorem total_roots (g : Bridge.Graph V E) (i : Fin N) (S : Finset V) (f : V → ℝ) (t : ℝ)
    (q : V → ℝ) : total (matrix g) (source i S f t) (fun _ => 1) (roots q) =
      ∫ σ, Real.exp (exchange g.left g.right (g.weaken q) σ +
        t * √2 * ∑ x ∈ S, f x * (√(q x) * (σ x).val i)) ∂LeeYang.prior V N := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [one_mul]
  congr 1
  have hj (x : V) : joined (roots q, σ) x = √(q x) • (σ x).val := by
    change |√(q x)| • (σ x).val = _
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [action]
  simp only [hj]
  congr 1
  · rw [matrix_sum g (F := fun x z => ⟪√(q x) • (σ x).val, √(q z) • (σ z).val⟫_ℝ)
      fun a c => real_inner_comm _ _]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, Bridge.Graph.weaken]
    ring
  · have h1 (x : V) : ⟪source i S f t x, √(q x) • (σ x).val⟫_ℝ =
        if x ∈ S then t * √2 * (f x * (√(q x) * (σ x).val i)) else 0 := by
      rw [source, field, cutoff, real_inner_smul_left, real_inner_smul_right,
        EuclideanSpace.inner_single_left]
      split_ifs
      · simp; ring
      · simp
    simp only [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

theorem vacuum_roots (hN : 2 ≤ N.val) (g : Bridge.Graph V E) (i : Fin N) (S : Finset V)
    (f : V → ℝ) (t : ℝ) {q : V → ℝ} (hq : ∀ x, 0 < q x) :
    vacuum (matrix g) (source i S f t) (roots q) = (∏ x, roots q x) * Path.weight g i S f t q := by
  rw [vacuum, shell, total_roots, Path.weight, ← mul_assoc]
  congr 1
  rw [radius, jacobian, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  have h0 : 0 < √(q x) := Real.sqrt_pos.mpr (hq x)
  have hN1 : ((N : ℕ) - 1 : ℕ) = (N : ℕ) - 2 + 1 := by omega
  change |√(q x)| ^ ((N : ℕ) - 1) = √(q x) * _
  rw [abs_of_pos h0, hN1, pow_succ, mul_comm]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hq x).le, half]
  congr 1
  push_cast [Nat.cast_sub hN]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
