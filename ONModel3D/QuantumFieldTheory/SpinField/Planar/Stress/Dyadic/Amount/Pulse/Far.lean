module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Shell

/-! # Exterior prediction of a spin and a magnetic displacement

The prediction is conditioned on an arbitrary set of exact exterior
angles and any finite table of continuous exterior signals with separate
white noise. The displacement bound uses a fixed-power shell transfer,
with no assumption on the susceptibility exponent.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

variable {ν : Grid.Law} {r s l : ℕ} {u : Site}

private theorem unit_sq (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    unit ν r ^ 2 = boxSum ν r / (r:ℝ)^3 :=
  Real.sq_sqrt (div_nonneg (NonGaussian.Threshold.boxSum_pos hν r).le (by positivity))

private theorem position_eq (x z : Site) (j : Fin 2) :
    field x j - field z j = (field 0 j - field (z-x) j) ∘ shift x := by
  funext σ
  change (σ x).val j - (σ z).val j = (σ (x+0)).val j - (σ (x+(z-x))).val j
  rw [add_zero,show x+(z-x)=z by abel]

/-- The constant is independent of the ambient free volume, the pin set,
the table and the position of the observed pair. -/
theorem estimate (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ Estimate ν C := by
  obtain ⟨A,hA,ha⟩ := envelope hν ht
  obtain ⟨B,hB,hb⟩ := shell hν ht hA ha
  obtain ⟨K,hK,hk⟩ := WallGate.heatedPinning ht
  let C := max (A*K*A) (2*A*K*B)
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨C,hC,?_⟩
  intro Λ S x z r hr hl hx hd I inst g hg hremote j
  have hw := (hk betaChi NonGaussian.Threshold.betaChi_pos.le le_rfl r hr).1
  have hi := interior hr hl
  have ht₀ := unit_nonneg ν r
  have ht₁ := NonGaussian.Threshold.boxSum_pos hν r
  have hx₀ : field x j = field 0 j ∘ shift x := by
    funext σ
    change (σ x).val j = (σ (x+0)).val j
    rw [add_zero]
  constructor
  · refine (gain_le hi hd (continuous_field x j) hg hremote).trans ?_
    rw [hx₀]
    have hx' := ha r 0 hr (by omega) 0 (Displacement.origin_mem 0) j
    have h0 : IsBoundedObservable (field 0 j) := coordinate_bounded 0 j
    have hp : prediction (field 0 j) r ≤ A * unit ν r := by
      rw [prediction_wall h0.1]
      have hj := (h0.gibbsAverage (box (r-1))).integrable (freeCube r)
      simpa only [integral_const, probReal_univ,one_smul] using
        integral_mono hj.abs (integrable_const _) hx'
    have hw' := square_le hr hl hK hw h0
      (depends_field j (Displacement.origin_mem r)) (mul_nonneg hA.le ht₀) hx'
    refine hw'.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hK.le)
      (mul_nonneg hA.le ht₀)).trans ?_)
    rw [← unit_sq hν r]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    exact le_of_eq (by ring)
  by_cases he : x = z
  · subst z
    simp only [sub_self,norm_zero,zero_div,mul_zero,gain,Posterior.Precision.mean,Pi.zero_apply,integral_zero,
      zero_pow (by decide : 2 ≠ 0),le_refl]
  obtain ⟨l,hen⟩ := norm_integer (z-x)
  have het := (norm_sub_rev x z).trans hen
  have hpos : 0 < (l:ℝ) := het ▸ norm_sub_pos_iff.mpr he
  have hl' : 1 ≤ l := Nat.cast_pos.mp hpos
  have hlr : 32*l ≤ r := by
    rw [het] at hx
    exact_mod_cast (show 32 * (l:ℝ) ≤ r by linarith)
  have hu : z-x ∈ box l := mem_box_norm.mpr hen.le
  have ho : IsBoundedObservable (field 0 j - field (z-x) j) :=
    (coordinate_bounded _ _).sub (coordinate_bounded _ _)
  have hd' := depends_sub j (Cut.box_subset (by omega : l ≤ r) hu)
  have hb' := ha.difference hr (by omega : 2*l ≤ r) hu j
  have hcost := square_le hr hl hK hw ho hd' (by positivity) hb'
  refine (gain_le hi hd ((continuous_field x j).sub (continuous_field z j)) hg hremote).trans ?_
  rw [position_eq,het]
  refine hcost.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb r l hl' hlr _ hu j) hK.le) (by positivity)).trans ?_)
  rw [← unit_sq hν r]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (by positivity))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far
end
