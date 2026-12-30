module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual adjacent-hole difference with one signed exterior
test. The error separates the quadratic source term, the transferred
contact subtraction and the displacement of the measured spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {T : Rate F.ν} {B C a r u v x d K E M : ℝ}
    {P : Pricing F.ν B} {z : Site} {H : Observable} {f : Point 2 → ℝ}

def shortCost (F : Frame) {B : ℝ} (P : Pricing F.ν B) (T : Rate F.ν) (C a r u x d K E : ℝ) :=
  let m := T.margin * u
  2 * P.A * prediction F.A (Count.inner (exp F.t) u) * (expense (8*m)^2 * P.C) +
    (P.A + transferCost P.A P.C 1) * T.bandPrice C a r u (d/64) x B (F.loss u B K E) +
    B * (T.trace C * a * u^(-r) + T.noise C * exp (-x)) *
      (P.magnetic * (m^(3/2:ℝ) + F.ρ/m*m^(-(3/4:ℝ))))

theorem Transition.cancel (p : F.Transition T u v C a r x) (hd : F.Ready P u)
    (hf : PositiveSource f B) (hh : IsBoundedObservable H) (z : Site) (m : ℝ) (ω : Point 2 → ℝ) :
    F.mean f (F.insert u z f ω * H) - F.mean f (F.insert v z f ω * H) =
      (F.through z f F.A H u - F.through z f F.A H v -
        F.read f (F.blank m z f) (shift z F.A * H * F.field (F.band u v z f))) +
        F.through z f (F.packet u v z f) H m -
        f (F.position z) * (F.count u - F.count v) *
          (F.mean f (F.point (F.position z) * H) - F.through z f F.bare H m) := by
  have hx := p.prepared.scalar.bounded
  rw [insert_read hd.smooth hx hf hh,insert_read hd.smooth hx hf hh,
    packet_read hd.smooth hx hd.positive p.adjacent p.prepared.room hd.resolution hf hh,
    ← F.correction_sub u v z ω]
  ring

theorem Transition.shorten (p : F.Transition T u v C a r x)
    (hd : F.Ready P u) (hd' : T.margin*u ≤ d) (hs : 8*d ≤ 1)
    (h : Edge K) (hK : 0 < K) (hf : PositiveSource f B)
    (he : F.Oscillation z u f E) (ho : F.Clear d z H M) (ω : Point 2 → ℝ) :
    |F.mean f (F.insert u z f ω * H) - F.mean f (F.insert v z f ω * H)| ≤
      F.shortCost P T C a r u x d K E * M := by
  let m := T.margin*u
  have hvm : v ≤ m := p.adjacent.2.trans (T.margin_mul hd.positive.le)
  have hm : 8*m ≤ 1 := (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 8)).trans hs
  have hready := hd.extend (p.adjacent.1.trans hvm) hm
  have h₁ := hd.linear p.adjacent.1 hvm hm p.prepared.scalar.bounded p.prepared.inner_scalar
    hf (ho.mono hd')
  have h₂ := p.read_packet hd hd' hs h hK hf he ho
  have h₃ := hready.bare_error hf (ho.mono hd')
  have hb : |f (F.position z) * (F.count u - F.count v)| ≤
      B * (T.trace C * a * u^(-r) + T.noise C * exp (-x)) := by
    rw [abs_mul,abs_of_nonneg (hf.range _).1]
    exact mul_le_mul (hf.range _).2 p.difference (abs_nonneg _)
      ((hf.range 0).1.trans (hf.range 0).2)
  rw [p.cancel hd hf ho.bounded z m ω]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (mul_le_mul hb h₃ (abs_nonneg _) ((abs_nonneg _).trans hb))).trans_eq
      (by unfold shortCost m; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
