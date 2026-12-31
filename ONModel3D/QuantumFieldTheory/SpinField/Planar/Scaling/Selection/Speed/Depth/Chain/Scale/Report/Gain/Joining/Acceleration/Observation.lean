module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Tilt
import Mathlib.Tactic.Positivity

/-! Read a finite microscopic experiment from any terminal
trajectory. Its local normalizations and real structure pass
unchanged to the letter weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Reference Reflect.Readout Metric Translation

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    {curve : ℂ → Data E U} {start : ℂ → U → E} {advance : ℂ → ℕ → E → E}
    {C b D γ r s L : ℝ} {M : ℕ} {mask : ℕ → Bool}
    {X : ℂ → State E U}

variable {A : Type} [MeasurableSpace A] {K : ℝ}
    {f : Family M C b D γ L s r curve start advance}

structure Observation (f : Family M C b D γ L s r curve start advance)
    (A : Type) [MeasurableSpace A] (K : ℝ) where
  base : Letters A
  zone : Finset Site
  read : Site → A → U →L[ℂ] ℂ
  off : ∀ x ∉ zone, ∀ a, read x a = 0
  bound : ∀ x a, ‖read x a‖ ≤ K
  P : AddSubgroup E
  Q : AddSubgroup U
  closed : IsClosed (Q : Set U)
  real : ∀ᶠ t : ℝ in 𝓝 0, Preserves (curve t) (start t) (advance t) P Q
  scalar : ∀ x a, ∀ u ∈ Q, (read x a u).im = 0

namespace Observation

variable (w : Observation f A K)

theorem real_near (ℓ : U →L[ℂ] ℂ) (hℓ : ∀ u ∈ w.Q, (ℓ u).im = 0) (m : ℕ → Bool) :
    RealNear (f.tilt ℓ m) := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto 0
  filter_upwards [w.real,ht.eventually (ball_mem_nhds _ f.patch.positive)] with t hp hs
  exact f.tilt_real ℓ hs hp w.closed hℓ m

variable [CompleteSpace U]

def trial (m : ℕ → Bool) : Tilt A where
  base := w.base
  zone := w.zone
  u x a := f.tilt (w.read x a) m
  off x hx a t := by rw [Family.tilt,w.off x hx]; rfl
  zero x a := f.tilt_zero _ _
  analytic x a := (f.tilt_smooth _ _).analyticOnNhd isOpen_ball 0 (mem_ball_self f.patch.positive)
  real x a := w.real_near (w.read x a) (w.scalar x a) m

theorem bound_trial (m : ℕ → Bool) (x : Site) (a : A) {t : ℂ} (ht : t ∈ ball (0:ℂ) s) :
    ‖(w.trial m).u x a t‖ ≤ K * price C L * ‖t‖ := by
  rw [mul_assoc]
  exact ((w.read x a).le_opNorm _).trans
    (mul_le_mul (w.bound x a) (f.v_le ht m) (norm_nonneg _)
      ((norm_nonneg _).trans (w.bound x a)))

end Observation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
