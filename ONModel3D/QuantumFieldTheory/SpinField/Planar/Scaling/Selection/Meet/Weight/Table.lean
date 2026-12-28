module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Decay
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The supremum space of weighted graph tables, its complexity
masks, and the change of weight supplying the stationary reserve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

open Asymptotics Real Filter Finset

open BoundedContinuousFunction

variable {Ω R ι : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {l : Filter ι}

/-- Multiplication by a bounded scalar on arbitrary graph labels. The
labels include the test position, so the sup norm is over the positions
as well. -/
def multiply (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R]
    (u : Ω → ℝ) (hu : ∀ x, |u x| ≤ 1) : (Ω →ᵇ R) →L[ℝ] (Ω →ᵇ R) := by
  let m (v : Ω →ᵇ R) (x : Ω) := u x • v x
  have hm (v : Ω →ᵇ R) (x : Ω) : ‖m v x‖ ≤ ‖v‖ := by
    rw [show m v x = u x • v x from rfl, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu x)).trans (v.norm_coe_le_norm x)
  let L : (Ω →ᵇ R) →ₗ[ℝ] (Ω →ᵇ R) :=
    { toFun := fun v => ofNormedAddCommGroupDiscrete (m v) ‖v‖ (hm v)
      map_add' := by
        intro v w
        ext x
        exact smul_add (u x) (v x) (w x)
      map_smul' := by
        intro c v
        ext x
        exact smul_comm (u x) c (v x) }
  exact L.mkContinuous 1 fun v => (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr
    (hm v) |>.trans_eq (one_mul _).symm

theorem multiply_apply (u : Ω → ℝ) (hu : ∀ x, |u x| ≤ 1) (v : Ω →ᵇ R) (x : Ω) :
    multiply R u hu v x = u x • v x := rfl

/-- Realize the weighted table as its weighted entries in a bounded
function space, independently of the cardinality of the label set. -/
def table (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R]
    (Λ : Ω → ℝ) (hΛ : ∀ x, 0 ≤ Λ x) : Space Ω (Ω →ᵇ R) R where
  size := Λ
  nonneg := hΛ
  read := BoundedContinuousFunction.evalCLM ℝ
  contract x := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact v.norm_coe_le_norm x
  norming v d hd := (BoundedContinuousFunction.norm_le hd).mpr
  mask L := multiply R (fun x => if Λ x ≤ L then 1 else 0) (by
    intro x
    split <;> simp)
  project L x v := by
    simp only [BoundedContinuousFunction.evalCLM_apply, multiply_apply]
    split <;> simp

/-- Forget a fixed positive margin by an actual change of weight. -/
def relax (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R]
    (Λ : Ω → ℝ) (hΛ : ∀ x, 0 ≤ Λ x) (d : ℝ) (hd : 0 ≤ d) :
    (Ω →ᵇ R) →L[ℝ] (Ω →ᵇ R) :=
  multiply R (fun x => exp (-d * Λ x)) (fun x => by
    rw [abs_of_pos (exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (hΛ x))

theorem relax_decay {Λ : Ω → ℝ} (hΛ : ∀ x, 0 ≤ Λ x)
    {d : ℝ} (hd : 0 < d) {v : ι → Ω →ᵇ R} (hv : v =O[l] fun _ => (1:ℝ)) :
    Decay l (table R Λ hΛ) (fun s => relax R Λ hΛ d hd.le (v s)) := by
  obtain ⟨K,hK,h⟩ := hv.exists_pos
  refine ⟨d,hd,K,hK.le,?_⟩
  filter_upwards [h.bound] with s hs
  intro x
  rw [norm_one, mul_one] at hs
  change ‖exp (-d * Λ x) • (v s) x‖ ≤ K * exp (-d * Λ x)
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (((v s).norm_coe_le_norm x).trans hs) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
