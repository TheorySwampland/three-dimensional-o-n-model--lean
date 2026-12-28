module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Mass

/-! A uniform absolute summation estimate on the finite reference
table. Its constant is independent of the near and far cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular

open Critical NonGaussian MeasureTheory
open Tail (nodes pairWeight truncate mem_nodes)
open Observation.Lattice (term)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B δ : ℝ}

def cost (a : Spacing) (x : Fin 2 → Site) : ℝ :=
  1 + (dist (latticePoint a.val (x 1)) (latticePoint a.val (x 0)))⁻¹

theorem cost_nonneg (a : Spacing) (x : Fin 2 → Site) : 0 ≤ cost a x := by
  unfold cost
  positivity

theorem cost_le (a : Spacing) (x : Fin 2 → Site) (hx : 1 ≤ dist (x 1) (x 0)) :
    cost a x ≤ 5 + 4 * (if x 1 - x 0 ∈ box (meshRadius a) then
      (meshRadius a : ℝ) * contactWeight (x 1 - x 0) else 0) := by
  let d := x 1 - x 0
  let R := meshRadius a
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast meshRadius_pos a
  have ha : a.val⁻¹ ≤ 2 * (R : ℝ) := by
    have h : (⌊a.val⁻¹⌋₊ : ℝ) ≤ R := Nat.cast_le.mpr (le_max_right _ _)
    linarith only [h, hr, Nat.lt_floor_add_one a.val⁻¹]
  rw [dist_eq_norm] at hx
  have hpos : 0 < ‖d‖ := zero_lt_one.trans_le hx
  have hd : ‖d‖⁻¹ ≤ 2 * contactWeight d := by
    rw [contactWeight, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hpos,
      div_mul_eq_mul_div, one_le_div (by positivity)]
    linarith only [show 1 ≤ ‖d‖ from hx]
  have he : cost a x ≤ 1 + 4 * ((R : ℝ) * contactWeight d) := by
    rw [cost, dist_sample_site, dist_eq_norm, mul_inv]
    refine add_le_add le_rfl ?_
    exact (mul_le_mul ha hd (inv_nonneg.mpr hpos.le) (by positivity)).trans_eq (by ring)
  refine he.trans ?_
  by_cases hh : d ∈ box R
  · rw [ite_eq_left hh]
    exact add_le_add (by norm_num) le_rfl
  rw [ite_eq_right hh, mul_zero, add_zero]
  have hu : (R : ℝ) * contactWeight d ≤ 1 := by
    rw [contactWeight, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact (lt_of_not_ge (mt mem_box_norm.mpr hh)).le.trans (le_add_of_nonneg_left zero_le_one)
  linarith only [hu]

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hδ : 1 < δ) (hB : 0 < B)
    (hr : ∀ R, Charge.Regular (boxSum ν) δ B R) (p : RealTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Spacing) (l : Fin 2 → Fin 2) (X : Finset (Fin 2 → Site)),
      (∀ x ∈ X, 1 ≤ dist (x 1) (x 0)) →
        ∑ x ∈ X, |term ν a l (fun _ => p) x| * cost a x ≤ C := by
  obtain ⟨D, hD, hd⟩ := inner hν hδ hB hr p
  obtain ⟨P, hP, hp⟩ := mass_bound hν (fun _ : Fin 2 => p)
  refine ⟨5 * P + 4 * D, by positivity, fun a l X hX => ?_⟩
  let f := fun x => |term ν a l (fun _ => p) x|
  have hu : ∑ x ∈ X, f x ≤ P :=
    ((summable_term l (fun _ => p) ν a).abs.sum_le_tsum X (fun _ _ => abs_nonneg _)).trans (hp a l)
  let Z := fun x : Fin 2 → Site => x 1 - x 0 ∈ box (meshRadius a)
  have hi := hd a l (X.filter Z) (fun _ hx => (Finset.mem_filter.mp hx).2)
  refine (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (cost_le a x (hX x hx))
    (abs_nonneg (term ν a l (fun _ => p) x))).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 5))
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4)))
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold f
  split <;> ring

theorem pair_le_term (hν : IsFreeBoundaryState betaChi ν) (p : RealTest) (a s : Spacing)
    (m : ℕ) (l : Fin 2 → Fin 2) (x : Fin 2 → Site) :
    |pairWeight ν a s p m x| * spinMoment ν l x ≤ |term ν a l (fun _ => p) x| := by
  have hx := (Mesh.input_of_free hν).positive 2 l x
  rw [pairWeight, term, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg (Contact.retained_nonneg _ _)]
  refine mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) (Contact.retained_le _ _)).trans ?_) hx
  simp only [weight, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
  rw [sampleCoeff, sampleCoeff, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa only [Real.norm_eq_abs] using Tail.dominated s p (latticePoint a.val (x j))

theorem table_mass (hν : IsFreeBoundaryState betaChi ν) (hδ : 1 < δ) (hB : 0 < B)
    (hr : ∀ R, Charge.Regular (boxSum ν) δ B R) (p : RealTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a s : Spacing) (m : ℕ), 0 < m → ∀ l : Fin 2 → Fin 2,
      ∑ x ∈ nodes ν a s p m, |pairWeight ν a s p m x| * spinMoment ν l x * cost a x ≤ C := by
  obtain ⟨C, hC, hc⟩ := uniform hν hδ hB hr p
  refine ⟨C, hC, fun a s m hm l => ?_⟩
  exact (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (pair_le_term hν p a s m l x) (cost_nonneg a x)).trans (hc a l _ fun _ hx =>
      (show (1 : ℝ) ≤ m by exact_mod_cast hm).trans (mem_nodes.mp hx).2.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular
end
