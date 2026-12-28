module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Barrier.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Trial

/-! A bounded loss for one fixed slit suffices to control the long
straight arm. The length of the uncut wing can be taken to infinity
before changing either the radius or the slit width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse
open Window.Pulse.Tube (Box)
open Window.Pulse.Tube.Box (Bound)


variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C d₀ b r e l p w : ℝ}

def Coarse (S : Finset Sweep.Site → ℝ) : Prop :=
  ∃ l e B : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ l ∧
    ∀ᶠ r : ℝ in atTop, ∀ p ≥ (4:ℝ), ∀ w ≥ (1:ℝ),
      contact S r (p^2*r) (w*r) ≤ Slot.trial S r (p^2) w l e + B

theorem trial_bound (hs : StripEntropy S b) (h : Box S Λ R)
    (hw : ∀ᵐ ω ∂Sweep.law, Bound Λ R ω C d₀) (hc : 0 ≤ C)
    (hp : 4 ≤ p) (he : 0 < e) (he' : e ≤ 1) (hl : e ≤ l)
    (hr : 0 < r) (hr' : d₀ ≤ e*r) (hw' : 0 ≤ w) :
    Slot.trial S r (p^2) w l e ≤ C * (14 + p + 2*p/e) :=
  (Slot.trial_le hs hr (sq_nonneg p) hw' he hl).trans
    (Barrier.long h hw hc hp he he' hr hr' (Slot.window_A ..) (Slot.window_B ..)
      (fun _ hx => Slot.bound_A hr (sq_nonneg p) hl hx)
      (fun _ hy => Slot.nonneg_B hr he hl hy))

theorem Coarse.sublinear (hh : Coarse S) (hs : StripEntropy S b) (h : Box S Λ R)
    (hw : ∀ᵐ ω ∂Sweep.law, Bound Λ R ω C d₀) (hc : 0 ≤ C) : Sublinear S := by
  obtain ⟨l,e,B,he,he',hl,hb⟩ := hh
  refine ⟨1+|B|+C*(15+2/e), by positivity, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hb,
    (tendsto_exp_atTop.const_mul_atTop he).eventually_ge_atTop d₀] with t ht hd p hp
  apply le_of_tendsto (long_limit hs (sq_nonneg p) t)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with w hw'
  rw [joint, mul_comm (exp t) (p^2),mul_comm (exp t) w]
  have hz := (ht p hp w hw').trans (add_le_add
    (trial_bound hs h hw hc hp he he' hl (exp_pos t) hd (zero_le_one.trans hw')) le_rfl)
  refine hz.trans ?_
  have hp' : 1 ≤ p := by linarith only [hp]
  have hc' := mul_le_mul_of_nonneg_left hp' hc
  have ha := (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) hp')
  rw [show 2*p/e = 2/e*p by ring]
  linarith only [hp',ha,hc']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm
end
