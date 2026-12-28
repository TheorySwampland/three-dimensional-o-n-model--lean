module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Induction

/-! The local two-point pairing against a low magnetic state
is determined by the separation and one projected trace. Spin
exchange reduces it to one real component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)
variable {v w : Point 2} {U : Tensor}

open NonGaussian.Pairing (WordBound)
open Crossing.Spectrum (partialWave)

variable {d e s : ℝ} {L : Bond.Line Q} (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ)
    (hw : WordBound Q) (hd : L.Dimension e) (hu : L.Dominates μ)

variable {x : Magnetic r.K Δ} (hx : Eigen (magneticExtension r.K) Δ d x)
    (hl : d ≤ e) (hv : v ≠ 0) (hv' : radius v < 1/3)
    (hs : ‖w‖ < 1/3) (hg : Good (shift ![v,-v] w))
include h hx

theorem vacuum_orthogonal (hd' : 0 < d) : ⟪x,vacuum r.K Δ⟫_ℝ = 0 := by
  have ht : UnitRadius (1/2) := ⟨by norm_num,by norm_num⟩
  have he := flow_symm h.conformal h.bounded ht x (vacuum r.K Δ)
  rw [hx _ ht,real_inner_smul_left,flow_vacuum h ht] at he
  have hn : (1/2:ℝ)^d ≠ 1 := (Real.rpow_lt_one ht.1.le (by norm_num) hd').ne
  by_contra hvac
  exact hn (mul_right_cancel₀ hvac (he.trans (one_mul _).symm))

include hw hd hu hl hv hv' hs hg

theorem translated_pair :
    ⟪x,pairAt r.K Δ (v+w) (-v+w)⟫_ℝ = (2 * radius v)^d * ⟪x,base r.K Δ⟫_ℝ := by
  have he := translation r h hw hd hu hx hl hv hv' hs hg
  have hz : shift ![v,-v] w = ![v+w,-v+w] := by funext j; fin_cases j <;> rfl
  rw [hz,plain,plain] at he
  rw [← half_pair r h hw hd hu hx hl hv (by linarith only [hv'])]
  simp only [pairAt,traceAt,Fin.sum_univ_two,add_sub_add_right_eq_sub,inner_sub_right,
    real_inner_smul_right,he]

theorem component (hd' : 0 < d)
    (hc : ⟪x,state (magneticExtension r.K) Δ ![0,0] ![v+w,-v+w]⟫_ℝ =
      ⟪x,state (magneticExtension r.K) Δ ![1,1] ![v+w,-v+w]⟫_ℝ) :
    ⟪x,state (magneticExtension r.K) Δ ![0,0] ![v+w,-v+w]⟫_ℝ =
      (2 * radius v)^(d-2*Δ) * ⟪x,base r.K Δ⟫_ℝ := by
  have he := translated_pair r h hw hd hu hx hl hv hv' hs hg
  rw [pairAt,traceAt,inner_sub_right,vacuum_orthogonal r h hx hd',sub_zero,
    real_inner_smul_right,Fin.sum_univ_two,inner_add_right,← hc,add_sub_add_right_eq_sub,
    radius_antipodal] at he
  have hp := mul_pos zero_lt_two (radius_pos hv)
  rw [Real.rpow_sub hp,div_mul_eq_mul_div,eq_div_iff (Real.rpow_pos_of_pos hp _).ne']
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
