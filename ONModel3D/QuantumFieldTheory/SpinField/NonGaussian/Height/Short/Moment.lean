module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.First
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Loss

/-! Both moments of the same forward mark use the actual incoming vertex. The constants and the size of the intact neighborhood precede the choice of the short length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short

open Filter MeasureTheory Budget Bridge Threshold Crossing
open Bridge.Prediction (region mem_region region_mono observedSites mem_observedSites)
open Relative (points block block_dist)
open Relative.Probe (points_in points_card lifted_points frame frame_inside frame_outside)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ : Finset Site} {s : Segment} {x y z : Site} {n i j N L D : ℕ}
    {a b w : ↥Λ} {q : ↥Λ → ℝ} {T Y : Finset ↥Λ}
    {K A η δ ρ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open Height.Local
variable {e : Axis} {B M : ℕ}
open Relative (duration)
open Critical (Spacing)
variable {F : Spacing → SpinConfiguration 2 → Field 2} {d c C : ℝ}

def Moments (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ d c C : ℝ) (M i : ℕ) : Prop :=
  ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {x : Site} {T : Finset ↥Λ},
    Intact q x (M*2^i) → points T = block (corner i x) i →
      ∀ (e : Axis) (a : ↥Λ),
        let H := freeGraph betaChi_pos.le Λ
        let Y := marks Λ e i x
        (∀ y ∈ Y, q y = 1) ∧
        c * (∑ b ∈ T, response H q a b) ≤ Trial.markMass H q a T Y / duration ν ρ i ∧
        secondMass H q a T Y (duration ν ρ i) ≤
          ENNReal.ofReal C * ∑ b ∈ T, ENNReal.ofReal (response H q a b) ∧
        (∑ y ∈ Y, response H q a y) ≤ (1/d) * ∑ b ∈ T, response H q a b

theorem moments (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hρ : 11/4 < ρ) (hρ' : ρ < 3) :
    ∃ (M : ℕ) (d c C : ℝ), 9 ≤ M ∧ 0 < d ∧ 0 < c ∧ 0 < C ∧ c^2/(4*C) ≤ 1 ∧
      ∀ᶠ i in atTop, outerRecord ν i → Moments ν ρ d c C M i := by
  obtain ⟨H,hH⟩ := Prediction.shrink hν
  obtain ⟨U,hu,he⟩ := Relative.Probe.frame_bound hν (by linarith : 0 ≤ ρ) hρ'
  obtain ⟨L,h,hL,hh,hp⟩ := Relative.Probe.record hν hF hW hρ hρ'
  obtain ⟨d,hd,hd'⟩ := Local.mean hν
  let M := max (H*16) L
  let c := d*h/(2*NearLeg.factor)
  have hM : 9 ≤ M := by unfold M; omega
  have hc : 0 < c := div_pos (mul_pos hd hh) (mul_pos zero_lt_two NearLeg.factor_pos)
  let C := U * (1/d) + c^2
  have hC : 0 < C := by unfold C; positivity
  have hu' : 0 < U * (1/d) := by positivity
  refine ⟨M,d,c,C,hM,hd,hc,hC,(div_le_one (by positivity)).mpr ?_,?_⟩
  · unfold C
    linarith only [hu',sq_nonneg c]
  filter_upwards [eventually_ge_atTop 1,hp,hd'] with n hn hp' hm
  intro hr Ω p z A hi ha f a
  let Y := marks Ω f n z
  have ha' : points A ⊆ frame z n := ha.le.trans ((parent_sub n z).trans (frame_inside z n))
  have h8 := hi.mono (Nat.mul_le_mul_right (2^n) (show 8 ≤ M by omega))
  have hy : points Y ⊆ region z (8*2^n) := (marks_eq (e := f) h8.inside).le.trans (front_sub ..)
  have hy' := hy.trans (frame_inside ..)
  obtain ⟨hsub,hfr⟩ := hi.frame hH hν (le_max_left ..)
  have hrow := hm hr hi.upper hfr
  have ht := hrow.total hd ha' (cell_card ha) a
  refine ⟨fun y h => h8.clean y (hy ((points_in Y).mpr h)),
    first hν (by omega) (le_max_right ..) hi ha hn (hp' hr) hd hrow f a,?_,?_⟩
  · refine (he hi.origin hi.nonneg hi.upper hsub hfr ha' hy' a).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => response_nonneg _ _ _ _),
      ← ENNReal.ofReal_mul hC.le]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left ht hu.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => response_nonneg ..)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (frame_subset hy')
      fun _ _ _ => response_nonneg ..).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
