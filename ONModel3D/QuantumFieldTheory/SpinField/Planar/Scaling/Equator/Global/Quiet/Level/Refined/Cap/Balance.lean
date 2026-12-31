module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The modular difference fixes the normalization of the two cap
fluxes. The physical state need only have the measured complementary
excess identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Filter Set Real
open Corner (disk)
open Corner.Mix (reading_unit)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x Ω : H} {F : ℝ → ℝ} {Δ T r : ℝ}
    {M : VonNeumannAlgebra H}

/-- Both sides use the same pure entropy difference. -/
def other (M : VonNeumannAlgebra H) (x Ω : H) (y : ℝ) :=
  y - Corner.Mix.reading M x Ω + Corner.Mix.reading M.commutant x Ω

theorem commutant (h : MirrorCap.Paired G ξ) (hx : ‖ξ T‖ = 1)
    (hr : r ∈ Ioo 0 π) (he : M = planeNet G.net (Metric.ball 0 (2*tan (r/2)))) :
    Corner.Mix.reading M.commutant (ξ T) G.vacuum = disk G (ξ T) (π-r) := by
  obtain ⟨J,hv,hj,hi⟩ := h
  let b := 2*tan (r/2)
  have hb : 0 < b := mul_pos two_pos
    (tan_pos_of_pos_of_lt_pi_div_two (half_pos hr.1) (by linarith only [hr.2]))
  have hJ := hi (4/b) (by positivity)
  rw [div_div_cancel₀ (by norm_num : (4:ℝ) ≠ 0)] at hJ
  rw [reading_unit hx,he,disk,MirrorCap.complementary_radius]
  exact (MirrorCap.Balance.reflected J (hj T) hv hJ).symm

theorem calibrated (h : MirrorCap.Paired G ξ) (hx : ‖ξ T‖ = 1)
    (hr : r ∈ Ioo 0 π) (he : M = planeNet G.net (Metric.ball 0 (2*tan (r/2))))
    (hp : excess G ξ F Δ T r = excess G ξ F Δ T (π-r)) (y : ℝ) :
    balance r y (other M (ξ T) G.vacuum y) = 4*cos r*(y - capEnergy F Δ T r) := by
  have hM : Corner.Mix.reading M (ξ T) G.vacuum = disk G (ξ T) r := by
    rw [reading_unit hx,he]
    rfl
  change capEnergy F Δ T r - disk G (ξ T) r = capEnergy F Δ T (π-r) - disk G (ξ T) (π-r) at hp
  have hz : balance r (capEnergy F Δ T r) (capEnergy F Δ T (π-r)) = 0 := by
    rw [balance,capEnergy,capEnergy,cos_pi_sub,sin_pi_sub]
    ring
  have hf : other M (ξ T) G.vacuum y = capEnergy F Δ T (π-r) + (y - capEnergy F Δ T r) := by
    rw [other,hM,commutant h hx hr he]
    linarith only [hp]
  rw [hf,← zero_add (4*cos r*(y - capEnergy F Δ T r)),← hz,← shift,add_sub_cancel]

theorem identify (h : MirrorCap.Paired G ξ) (hx : ‖ξ T‖ = 1)
    (hr : r ∈ Ioo 0 π) (hc : cos r ≠ 0)
    (he : M = planeNet G.net (Metric.ball 0 (2*tan (r/2))))
    (hp : excess G ξ F Δ T r = excess G ξ F Δ T (π-r)) {y : ℝ} {v : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 y))
    (hb : Tendsto (fun n => balance r (v n) (other M (ξ T) G.vacuum (v n))) atTop (𝓝 0)) :
    y = capEnergy F Δ T r := by
  simp only [calibrated h hx hr he hp] at hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp (tendsto_nhds_unique
    ((hv.sub_const (capEnergy F Δ T r)).const_mul (4*cos r)) hb)).resolve_left
      (mul_ne_zero (by norm_num) hc))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
end
