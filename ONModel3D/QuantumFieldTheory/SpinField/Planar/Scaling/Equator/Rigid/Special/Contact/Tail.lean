module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even

/-! # Exterior shell for both Ward motions

The distant-word estimate supplies a full power of the radius ratio.
For the quadratic field this pays the size of the exterior kernel,
leaving the physical radius of the marked set and a positive power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian QFTInfra.Foundation Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (Raw moment vector)
open Ward.Detector (point)
open Trace (Motion)

open MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open Thermal.Dose.Transport (magnet magnet_pos)

private theorem distant {R : ℕ} (hr : 1 ≤ R) {z : Site} (hz : z ∈ offsets (64*R)) :
    20*(R:ℝ) < ‖z‖ := by
  have he : z ∉ box (64*R-1) := (Finset.mem_sdiff.mp hz).2
  exact (show 20*(R:ℝ) ≤ ((64*R-1:ℕ) : ℝ) by
    exact_mod_cast (by omega : 20*R ≤ 64*R-1)).trans_lt
      (lt_of_not_ge (fun hw => he (mem_box_norm.mpr hw)))

private theorem outside_bound {R : ℕ} (hr : 1 ≤ R) (a : Spacing) (ha : 1 ≤ a.val * R)
    (q : Motion) {z : Site} (hz : z ∈ offsets (64*R)) (i j : Fin 3) :
    |kernel a (64*R) (localField q a 0) i j z| ≤ 5120*(a.val * R) := by
  have hm : 0 < 64*R := by omega
  cases q with
  | dilation => exact (kernel_linear hm hz a i j).trans (by linarith only [ha])
  | special => exact (kernel_quadratic hm hz a i j).trans_eq (by push_cast; ring)

theorem far (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε C D : ℝ, 0 < ε ∧ 0 < C ∧ 0 < D ∧
      ∀ {n h l R : ℕ} {U : Discrete.Raw} {E : ℝ}
        (k : Fin n → Fin 2) (x : Fin n → Site) (q : Motion) (a : Spacing),
      1 ≤ h → 16*h ≤ l → l ≤ R → 1 ≤ a.val*R → 0 ≤ E →
      (∀ i j, IsScalarProbe (fun σ => U σ i j)) →
      (∀ i j, DependsOn (fun σ => U σ i j) (box R : Set Site)) →
      (∀ i j, (∫ σ, U σ i j ∂ν.toMeasure) = 0) →
      (∀ i j, prediction (fun σ => U σ i j) R ≤ E/(R:ℝ)^3) →
      (∀ i, x i ∈ box (l/4)) →
      (∀ i j, i ≠ j → 8*(h:ℝ) ≤ ‖x i-x j‖) →
      |exterior ν q a U k x (64*R)| ≤
        C * E * (a.val*l) * ((l:ℝ)/R)^ε * (D * magnet ν h)^n := by
  obtain ⟨ε,C,D,hε,hC,hD,H⟩ := Even.far_word hν
  refine ⟨ε,9 * 300^3 * 5120 * C,D,hε,by positivity,hD,?_⟩
  intro n h l R U E k x q a hh hl hr ha he hU hu h₀ hpred hx hs
  have hR : 1 ≤ R := by omega
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hv : 0 < a.val := a.property
  have hm := magnet_pos hν hh
  let B := C * ((l:ℝ)/R)^(1+ε)
  let Z := (D * magnet ν h)^n
  have hB : 0 ≤ B := by unfold B; positivity
  have hZ : 0 ≤ Z := by unfold Z; positivity
  unfold exterior shell
  simp only [zero_add]
  refine (shell_bound hR (X := 5120*(a.val*R)) (by positivity)
    (Y := B*E*Z) (by positivity) (kernel a (64*R) (localField q a 0))
    (fun i j => moment ν k x (fun σ => U σ i j))
    (fun _ hz => outside_bound hR a ha q hz) ?_).trans_eq ?_
  · intro z hz i j
    exact (H k x hh hl hr (distant hR hz) (hU i j) (hu i j) (h₀ i j) hx hs).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpred i j) hB) hZ).trans_eq
        (by unfold Z B; ring))
  unfold B Z
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  rw [Real.rpow_add (by positivity : 0 < (l:ℝ) / R) 1 ε,Real.rpow_one]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
