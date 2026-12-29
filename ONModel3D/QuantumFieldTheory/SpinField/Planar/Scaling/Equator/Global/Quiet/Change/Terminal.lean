module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The terminal mixed-radius reading recovers the prescribed
level on the original sequence. The time cutoff and the radius
distribution are the same as in the two-shoulder comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Filter Set Real MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Loop Loop.Time Loop.Time.Recovery
open Window (aperture table ReadingLimit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ProbabilityMeasure ℝ}
    {α p z γ q T c : ℝ} {t : ℕ → ℝ}

theorem terminal (hν : IsFreeBoundaryState betaChi ν)
    (h : Calm (entropy ν) α p z γ t)
    (hq : ReadingLimit (table (potential (entropy ν) α p) z) t 0 q)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2)
    (hT : 0 < T) (n : ℕ) (hc : c ∈ Ioc (0:ℝ) 1) :
    ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ w ∈ Icc (c*exp (aperture z j)) (exp (aperture z j)/32),
      ∀ᶠ i in atTop,
        |value (entropy ν) ρ T n (t i) w - Ratio.mass T n * (2*q)| ≤ C * exp (-(γ/3)*j) := by
  have hu : 0 ≤ T+2 := by linarith only [hT]
  obtain ⟨P,hP,hp⟩ := raw_profile hν h hq T
  obtain ⟨A,hA,ha⟩ := angle_profile hν h hq T
  obtain ⟨G,hG,hg⟩ := h.physical hν hc.1 1 (T+2) hu
  obtain ⟨M,hM,hm⟩ := (Relative.motion hν h).upper 0 (T+2) hu
  have hct := hc.1
  have hpt := h.power.1
  have hn : 0 ≤ Ratio.mass T n :=
    intervalIntegral.integral_nonneg hT.le fun u _ => (Potential.cutoff_range T n u).1
  refine ⟨Ratio.mass T n * (6*(1/c/p)*A + 3*π*G + 2*P + 12*π*(2*(1/c/p)*M)),
    by positivity,?_⟩
  filter_upwards [hp,ha,hg,hm] with j h₁ h₂ h₃ h₄ w hw
  have hx := h.aperture_small j
  let E := exp (-(γ/3)*j)
  have he : 0 < E := exp_pos _
  have hδ : exp (-γ*j) ≤ E :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [h.gamma]) (Nat.cast_nonneg _))
  filter_upwards [h₁,h₂,h₃,h₄] with i hi hj hk hl
  have hh := hl.trans (mul_le_mul_of_nonneg_left hδ hM)
  have hv := value_bound (q := q) (s := t i) (A := 6*(1/c/p)*(A*E) + 3*π*(G*E) + 2*(P*E))
    (B := 12*π) hν hρ hT h.power hx hc.1 hw (by positivity) (by positivity)
    (fun _ hb _ _ hr hR hh ht hu => transfer_bound hν h.power hx hc hw hi hj hk hb hr hR hh ht hu) n
  refine (hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity))
      (by positivity))) hn)).trans_eq ?_
  unfold E
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
