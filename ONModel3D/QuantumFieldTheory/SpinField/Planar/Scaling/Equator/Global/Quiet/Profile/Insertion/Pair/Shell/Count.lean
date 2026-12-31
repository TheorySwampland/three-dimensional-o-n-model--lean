module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Counter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single bound for the magnetic count at unit radius controls
every proportional hole. The dyadic summation uses a fixed upper
rate, so the coefficient stays bounded as the sample rate vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

variable {ν : State} {F : Frame} {T : Rate F.ν} {r q x a η μ C l G : ℝ}
    {z : Site} {ω : Point 2 → ℝ}

def countUnit (T : Rate ν) (C G η μ : ℝ) :=
  (T.trace C + T.noise C)*dyadicCost η*μ^(-η) + G

theorem Chain.count_bound (h : F.Chain T C a q x l 1)
    (hr : r ∈ Ioc (0:ℝ) 1) (hm : μ ∈ Ioc (0:ℝ) 1) (hl : l ≤ μ*r)
    (hη : 0 < η) (hq : q ≤ η) (hx : exp (-x) ≤ a)
    (hc : |F.correction 1 z ω| ≤ G*a) :
    RadiusBound r (countUnit T C G η μ * a) (-η) |F.correction (μ*r) z ω| := by
  have hp := mul_pos hm.1 hr.1
  have hu := (mul_le_of_le_one_left hr.1.le hm.2).trans hr.2
  have h₁ := T.E.positive
  have h₂ := Count.volumeCost_pos
  have h₃ := (h _ ⟨hl,hu⟩ _ ⟨le_rfl,by linarith only [hp]⟩).cost
  have h₄ : 0 ≤ T.noise C := by unfold Rate.noise; positivity
  have h₅ := zero_le_one.trans (dyadicCost_ge hη)
  have ha := (h.slice hl le_rfl).correction hp hu le_rfl hη hq z ω
  have hb := (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ha)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx h₄)) h₅)
      (by positivity : 0 ≤ (μ*r)^(-η))) hc)
  have hg := (abs_nonneg _).trans hc
  have hd : G*a ≤ G*a*r^(-η) :=
    ((RadiusBound.constant r hg).weaken hr (neg_nonpos.mpr hη.le)).le
  refine ⟨abs_nonneg _,hb.trans ((add_le_add le_rfl hd).trans_eq ?_)⟩
  rw [mul_rpow hm.1.le hr.1.le]
  unfold countUnit
  ring

theorem Transition.scalar_bound (p : F.Transition T (μ*r) (μ*r) C a q x)
    (hr : r ∈ Ioc (0:ℝ) 1) (hm : μ ∈ Ioc (0:ℝ) 1) (hq : q ≤ η) :
    RadiusBound r (64^4*C*μ^(-(3+η)) * a) (-(3+η))
      (prediction F.A (Count.inner (exp F.t) (μ*r))) := by
  have hb := p.prepared.radius.1
  have ha := p.size
  have hc := p.cost
  refine ⟨prediction_nonneg ..,?_⟩
  calc
    _ ≤ 64^4*C*a*(μ*r)^(-q)/(μ*r)^3 := by
      rw [le_div_iff₀ (pow_pos hb _),mul_comm]
      exact p.prepared.price
    _ = 64^4*C*a*(μ*r)^(-(3+q)) := by
      rw [show -(3+q) = -q-3 by ring,rpow_sub hb]
      norm_num
      ring
    _ ≤ 64^4*C*a*(μ*r)^(-(3+η)) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hb p.prepared.radius.2 (by linarith only [hq])) (by positivity)
    _ = _ := by rw [mul_rpow hm.1.le hr.1.le]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
