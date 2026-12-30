module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single coefficient for all adjacent holes in the prescribed
range. It is independent of the smoothing radius, the inner and
outer walls, and the small positive normalization rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Real Set Stress.Fixed
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

namespace Short

variable {ν : State} {B C K H : ℝ}

def coefficient (P : Pricing ν B) (T : Rate ν) (C K H : ℝ) :=
  quadratic P T C + (P.A + Frame.transferCost P.A P.C 1) * band T C B K H + displacement P T C

theorem coefficient_nonneg (P : Pricing ν B) (T : Rate ν)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 < K) (hH : 0 ≤ H) :
    0 ≤ coefficient P T C K H := by
  have h₀ := P.magnetic_pos
  have h₁ := P.wall.pos
  have h₂ := P.field.positive
  have h₃ := T.E.positive
  have h₄ := Count.volumeCost_pos
  have h₅ := T.positive
  have h₆ : 0 < T.margin := by linarith only [T.margin_ge]
  have h₇ := Frame.transferCost_pos h₁ h₂ (by norm_num : (1:ℝ) < 9/4)
  unfold coefficient quadratic band contact displacement expense Rate.trace Rate.noise
  positivity

end Short

namespace Frame

variable {F : Frame} {T : Rate F.ν} {B C K H a r x u v d σ E M : ℝ}
    {P : Pricing F.ν B} {f : Point 2 → ℝ} {z : Site} {Y : Observable}

theorem Transition.shortCost_le (p : F.Transition T u v C a r x) (hd : F.Ready P u)
    (h : Short.Radii T u d σ) (hx : 0 ≤ x) (hs : F.ρ ≤ u^2)
    (hB : 0 ≤ B) (hK : 0 < K) (hH : 0 ≤ H) (he : E ≤ H*u^σ) :
    F.shortCost P T C a r u x d K E ≤
      Short.coefficient P T C K H * Short.power T a r x u d σ := by
  have ht := transferCost_pos P.wall.pos P.field.positive (by norm_num : (1:ℝ) < 9/4)
  have h₁ := h.band_le (r := r) (x := x) hd.large hs hB hK hH he p.cost p.size
  unfold shortCost Short.coefficient
  rw [add_mul (Short.quadratic P T C + _),add_mul (Short.quadratic P T C),
    mul_assoc _ (Short.band T C B K H)]
  exact add_le_add (add_le_add (Short.quadratic_le p h P)
    (mul_le_mul_of_nonneg_left h₁ (add_pos P.wall.pos ht).le))
    (Short.displacement_le p h P hB hs hx)

theorem Transition.adjacent_bound (p : F.Transition T u v C a r x)
    (hd : F.Ready P u) (hd' : T.margin*u ≤ d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hx : 0 ≤ x) (hρ : F.ρ ≤ u^2)
    (h : Edge K) (hK : 0 < K) (hf : PositiveSource f B)
    (hH : 0 ≤ H) (he : F.Oscillation z u f (H*u^σ))
    (ho : F.Clear d z Y M) (ω : Point 2 → ℝ) :
    |F.mean f (F.insert u z f ω * Y) - F.mean f (F.insert v z f ω * Y)| ≤
      Short.coefficient P T C K H * Short.power T a r x u d σ * M := by
  have hr : Short.Radii T u d σ := ⟨hd.positive,
    by linarith only [T.margin_mul hd.positive.le,hd',hd.positive],
    by linarith only [hs],hσ.1,hσ.2⟩
  have hb := (hf.range 0).1.trans (hf.range 0).2
  exact (p.shorten hd hd' hs h hK hf he ho ω).trans (mul_le_mul_of_nonneg_right
    (p.shortCost_le hd hr hx hρ hb hK hH le_rfl) ho.nonneg)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
