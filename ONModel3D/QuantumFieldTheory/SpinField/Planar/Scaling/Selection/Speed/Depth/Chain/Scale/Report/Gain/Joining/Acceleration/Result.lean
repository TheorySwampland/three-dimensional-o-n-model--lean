module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After fixing the block size, shrink the parameter ball once
for all levels. The microscopic tilt and the unlabelled trajectory
are taken from the same sweep limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {d : Data E U} {init : U → E} {step : ℕ → E → E} {mask : ℕ → Bool}
    {x y z : State E U} {ρ θ ε δ : ℝ}

variable {P : Type*} [NormedAddCommGroup P]
    {L : ℝ} {curve : P → Data E U} {start : P → U → E} {advance : P → ℕ → E → E}

structure Input (C b D γ L : ℝ) (curve : P → Data E U)
    (start : P → U → E) (advance : P → ℕ → E → E) : Prop where
  positive : 0 < L
  linear : ∀ᶠ t in 𝓝 (0:P), (curve t).Bounds C b D γ
  origin : ∀ᶠ t in 𝓝 (0:P), ‖start t 0‖ ≤ L*‖t‖
  small : ∀ η > (0:ℝ), ∃ r > (0:ℝ), ∀ᶠ t in 𝓝 (0:P),
    (curve t).Local (start t) (advance t) r η

def price (C L : ℝ) := 2*(1+C^2)*L

theorem price_pos (C : ℝ) (hL : 0 < L) : 0 < price C L := by unfold price; positivity

theorem Input.trials (h : Input C b D γ L curve start advance) (hs : Budget M C b D γ) :
    ∃ r > (0:ℝ), ∀ᶠ t in 𝓝 (0:P), Trial M C b D γ r (price C L * ‖t‖)
      (curve t) (start t) (advance t) := by
  obtain ⟨r,hr,hh⟩ := h.small _ (half_pos (mul_pos hs.slack_pos hs.rate_pos))
  have hu : Tendsto (fun t : P => 2*(price C L*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:P)).const_mul (price C L)).const_mul 2
  refine ⟨r,hr,?_⟩
  filter_upwards [hh,h.linear,h.origin,hu.eventually_le_const hr] with t ht hn ho he
  exact ⟨hs,hn,ht,he,(mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ 1+C^2)).trans_eq
    (by unfold price; ring)⟩

def full : ℕ → Bool := fun _ => true

def Background (init : U → E) (step : ℕ → E → E) (v : U) (B : ℕ → E) : Prop :=
  B 0 = init v ∧ ∀ j, B (j+1) = step j (B j)

theorem Trial.result (h : Trial M C b D γ r a d init step)
    (hx : Solution d init step full (slack b D γ) (rate b D γ) a x) :
    ‖x.v‖ ≤ a ∧ (∀ j, ‖d.field x j‖ ≤ 2*a*rate b D γ^j) ∧
      Background init step x.v (d.field x) := by
  refine ⟨?_,fun j => ?_,d.initial _ _ _ _ hx.fixed,fun j => d.layer _ _ _ _ hx.fixed rfl⟩
  · simpa only [show (0 : State E U).v = 0 from rfl,sub_zero] using hx.small.start
  have he := field_close h.scale h.bounds hx.small j
  rw [d.field_zero,sub_zero,← mul_assoc] at he
  exact he

variable [CompleteSpace E] [CompleteSpace U]

theorem solve (hs : Budget M C b D γ) (h : Input C b D γ L curve start advance) :
    ∃ K > (0:ℝ), ∀ᶠ t in 𝓝 (0:P), ∃ (v : U) (B : ℕ → E),
      ‖v‖ ≤ K*‖t‖ ∧ (∀ j, ‖B j‖ ≤ K*‖t‖*rate b D γ^j) ∧
        Background (start t) (advance t) v B := by
  have hp := price_pos C h.positive
  obtain ⟨r,_,hr⟩ := h.trials hs
  refine ⟨2*price C L,by positivity,?_⟩
  filter_upwards [hr] with t ht
  obtain ⟨x,hx⟩ := ht.solve full
  obtain ⟨hv,hB,hb⟩ := ht.result hx
  simp only [mul_assoc] at hB ⊢
  exact ⟨_,_,hv.trans (le_mul_of_one_le_left (by positivity) one_le_two),hB,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
