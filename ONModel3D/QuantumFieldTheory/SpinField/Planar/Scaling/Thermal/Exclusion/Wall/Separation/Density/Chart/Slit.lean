module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Axes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the thin-column bound in a translated and permuted chart.
Only the coordinate along the slit uses the radius bound. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open StatisticalMechanics MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

open Equator.Arm.Opening.Guard
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem spot_local (π : Equiv.Perm (Fin 3)) (a b : ℤ) (x : Site) :
    (spot (1,0) (locate π a b x)).re = (x (π 1):ℝ)-b ∧
    (spot (1,0) (locate π a b x)).im = (x (π 2):ℝ) := by
  simp [spot,position,locate,center,axes_apply,sub_eq_neg_add]

private theorem flat_local (π : Equiv.Perm (Fin 3)) (a b : ℤ) (x : Site) :
    locate π a b x 0 = 0 ↔ x (π 0) = a := by
  simp [locate,center,axes_apply]
  omega

theorem slit (hν : IsFreeBoundaryState betaChi ν)
    (s ε : ℝ) (hs : 0 < s) (he : 0 < ε) :
    ∃ w > (0:ℝ), ∀ᶠ r : ℝ in atTop, ∀ i k : Fin 3, i ≠ k →
      ∀ (a b : ℤ) (J P Q : Finset Site),
      (∀ x ∈ J, x i = a) →
      (∀ x ∈ P, x i = a ∧ |(x k : ℝ)-b| ≤ w*r ∧ ‖x‖ ≤ r) →
      (∀ x : Site, x i = a → ∀ y ∈ P, ‖x-y‖ ≤ s*r → x ∈ J ∨ |(x k : ℝ)-b| ≤ w*r) →
      (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x-y‖) → Layer.cmi ν J P Q ≤ ε := by
  let K := 1+s
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨w,hw,h⟩ := Equator.Arm.Opening.Guard.slit hν (dense hν) (s/K) ε
    (div_pos hs hK) he
  refine ⟨w*K,mul_pos hw hK,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop hK).eventually h,eventually_gt_atTop (0:ℝ)]
    with r hr hr₀ i k hik a b J P Q hJ hP hnear hsep
  dsimp only [id] at hr
  obtain ⟨π,hi,hk⟩ := two_axes hik
  have hu : 0 ≤ s*r := (mul_pos hs hr₀).le
  have h₁ : s/K*(K*r) = s*r := by rw [← mul_assoc,div_mul_cancel₀ _ hK.ne']
  have h₂ (x : Site) (hx : |(x k : ℝ)-b| ≤ w*K*r) (hy : ‖x‖ ≤ r+s*r) :
      spot (1,0) (locate π a b x) ∈ Column w (K*r) := by
    refine ⟨?_,?_⟩
    · rw [(spot_local ..).1,hk,← mul_assoc]
      exact hx
    rw [(spot_local ..).2]
    have hx' := norm_le_pi_norm x (π 2)
    rw [Int.norm_eq_abs] at hx'
    unfold K
    linarith only [hx',hy,hu,hr₀]
  rw [← locate_cmi hν π a b]
  refine hr (1,0) (by simp [mem_cell]) _ _ _ ?_ ?_ ?_ ?_ ?_
  · intro z
    obtain ⟨x,rfl⟩ := chart_onto π a b z
    rw [mem_local,flat_local,hi]
    exact hJ x
  · intro z
    obtain ⟨x,rfl⟩ := chart_onto π a b z
    rw [mem_local,flat_local,hi]
    exact fun hx => (hP x hx).1
  · intro z
    obtain ⟨x,rfl⟩ := chart_onto π a b z
    rw [mem_local]
    exact fun hx => h₂ x (hP x hx).2.1 ((hP x hx).2.2.trans (le_add_of_nonneg_right hu))
  · intro z
    obtain ⟨x,rfl⟩ := chart_onto π a b z
    rw [flat_local,hi]
    intro hx v
    obtain ⟨y,rfl⟩ := chart_onto π a b v
    rw [mem_local,chart_distance,h₁,mem_local]
    intro hy hd
    refine (hnear x hx y hy hd).imp_right (fun hh => h₂ x hh ?_)
    have ht := norm_add_le (x-y) y
    rw [sub_add_cancel] at ht
    exact ht.trans (by linarith only [hd,(hP y hy).2.2])
  intro z
  obtain ⟨x,rfl⟩ := chart_onto π a b z
  rw [mem_local]
  intro hx v
  obtain ⟨y,rfl⟩ := chart_onto π a b v
  rw [mem_local,chart_distance,h₁]
  exact hsep x hx y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
