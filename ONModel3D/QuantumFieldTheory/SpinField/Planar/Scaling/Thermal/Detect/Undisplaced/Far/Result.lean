module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Far.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Far.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Far.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall

/-! Distant readings gain little on a spin and less on a short difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Far

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Pulse
open Stress.Fixed.Construction.Mesh.Root.Pulse.Far

variable {β : ℝ}

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

variable {ν : Grid.Law} {η c d : ℝ}

private theorem unit_sq (hν : Row β ν) (r : ℕ) :
    unit ν r ^ 2 = boxSum ν r / (r:ℝ)^3 :=
  Real.sq_sqrt (div_nonneg (hν.boxSum_pos r).le (by positivity))

private theorem position_eq (x z : Site) (j : Fin 2) :
    Far.field x j - Far.field z j = (Far.field 0 j - Far.field (z-x) j) ∘ shift x := by
  funext σ
  change (σ x).val j - (σ z).val j = (σ (x+0)).val j - (σ (x+(z-x))).val j
  rw [add_zero,show x+(z-x)=z by abel]

/-- The constant is independent of the ambient free volume, the pin set,
the table and the position of the observed pair. -/
theorem estimate (ht : Current.BoundedTwist) (hη : 0 < η) (hc : 0 < c)
    (hg : Reheat.Growth η c d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : Grid.Law), Row β ν →
      ∀ H : ℕ, (H:ℝ) * Thermal.m β ≤ 1 → Estimate β ν C H := by
  obtain ⟨A,hA,harm⟩ := envelope ht hη hc hg
  obtain ⟨B,hB,hb⟩ := shell ht hA
  obtain ⟨K,hK,hk⟩ := WallGate.heatedPinning ht
  let C := max (A*K*A) (2*A*K*B)
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨C,hC,?_⟩
  intro β ν hν H hmass Λ S x z r hr hrH hl hx hd I inst g hg hremote j
  have ha := harm β ν hν H hmass
  have hw := (hk β hν.pos.le hν.le r hr).1
  have hi := interior hr hl
  have ht₀ := unit_nonneg ν r
  have ht₁ := hν.boxSum_pos r
  have hx₀ : Far.field x j = Far.field 0 j ∘ shift x := by
    funext σ
    change (σ x).val j = (σ (x+0)).val j
    rw [add_zero]
  constructor
  · refine (gain_le (β := β) hi hd (continuous_field x j) hg hremote).trans ?_
    rw [hx₀]
    have hx' := ha r 0 hr hrH (by omega) 0 (Displacement.origin_mem 0) j
    have h0 : IsBoundedObservable (Far.field 0 j) := coordinate_bounded 0 j
    have hp : prediction β (Far.field 0 j) r ≤ A * unit ν r := by
      rw [prediction_wall h0.1]
      have hj := (bounded_update (β := β) h0 (box (r-1))).integrable (freeCube β r)
      simpa only [integral_const, probReal_univ,one_smul] using
        integral_mono hj.abs (integrable_const _) hx'
    have hw' := square_le hν.pos.le hr hl hK hw h0
      (depends_field j (Displacement.origin_mem r)) (mul_nonneg hA.le ht₀) hx'
    refine hw'.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hK.le)
      (mul_nonneg hA.le ht₀)).trans ?_)
    rw [← unit_sq hν r]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    exact le_of_eq (by ring)
  by_cases he : x = z
  · subst z
    simp only [sub_self,norm_zero,zero_div,mul_zero,Far.gain,Posterior.Precision.mean,Pi.zero_apply,integral_zero,
      zero_pow (by decide : 2 ≠ 0),le_refl]
  obtain ⟨l,hen⟩ := norm_integer (z-x)
  have het := (norm_sub_rev x z).trans hen
  have hpos : 0 < (l:ℝ) := het ▸ norm_sub_pos_iff.mpr he
  have hl' : 1 ≤ l := Nat.cast_pos.mp hpos
  have hlr : 32*l ≤ r := by
    rw [het] at hx
    exact_mod_cast (show 32 * (l:ℝ) ≤ r by linarith)
  have hu : z-x ∈ box l := mem_box_norm.mpr hen.le
  have ho : IsBoundedObservable (Far.field 0 j - Far.field (z-x) j) :=
    (coordinate_bounded _ _).sub (coordinate_bounded _ _)
  have hd' := depends_sub j (Cut.box_subset (by omega : l ≤ r) hu)
  have hb' := ha.difference hr hrH (by omega : 2*l ≤ r) hu j
  have hcost := square_le hν.pos.le hr hl hK hw ho hd' (by positivity) hb'
  refine (gain_le (β := β) hi hd ((continuous_field x j).sub (continuous_field z j)) hg hremote).trans ?_
  rw [position_eq,het]
  refine hcost.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb β ν hν H ha r l hl' hlr hrH _ hu j) hK.le) (by positivity)).trans ?_)
  rw [← unit_sq hν r]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (by positivity))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Pulse.Far
end
