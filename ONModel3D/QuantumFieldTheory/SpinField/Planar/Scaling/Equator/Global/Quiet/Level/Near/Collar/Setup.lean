module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Collar.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common field parameters for the front hemisphere and the reflected
one. The same response estimate works for all local comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Collar

open Critical Critical.Interaction Real Set MeasureTheory NonGaussian
open Collision (State)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open QFTInfra.Foundation (Point)
open Near.Rim (odd even)
open Mean (profile sample)
open Ward (atField)
open scoped ContDiff

variable {Q : FieldLaw 2} {a Δ κ c l T m s ε C r L : ℝ} {x : Point 2}
    {hu : Stress.UnitCovariance (Q.map fun w => a • w) Δ}

structure Setup (hu : Stress.UnitCovariance (Q.map fun w => a • w) Δ)
    (κ l T m s ε C r L : ℝ) : Prop where
  dim : Δ ∈ Ioo (0:ℝ) (3/2)
  angle : κ < 1
  ratio : 0 < l
  large : 1 ≤ upper (3-Δ) κ T
  source : 0 < T
  scale : 0 < m
  floor : l*m^(3-Δ) ≤ T
  width : 0 < s
  thin : s ≤ 1/8
  probe : 0 < ε
  fit : m*ε ≤ 2
  price : 0 ≤ C
  locality : Screen.Shields hu (lower (3-Δ) l) (m*gap s) C
  step : 1 ≤ r
  reach : r ≤ L
  first : Local.Ready hu T (odd Δ T (2*s)) (2*gap s) L
  second : Local.Ready hu T (even Δ T (2*s)) (2*gap s) L

def leak (hu : Stress.UnitCovariance (Q.map fun w => a • w) Δ) (κ T ε C : ℝ) :=
  Screen.error hu C ε (upper (3-Δ) κ T)

variable (hc : Stress.ConformalLaw (Q.map fun w => a • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => a • w))
    (h : Setup hu κ l T m s ε C r L)

local notation "d" => (3-Δ)
local notation "A" => upper d κ T

include h in
theorem Setup.degree : 0 < d := by linarith only [h.dim.2]

include h in
theorem Setup.fit_odd : odd Δ T (2*s) ≤ T :=
  (le_mul_of_one_le_left h.first.nonneg
    (by linarith only [h.step,h.reach] : 1 ≤ 4*L)).trans h.first.fit

include h in
theorem Setup.leak_nonneg : 0 ≤ leak hu κ T ε C :=
  mul_nonneg (Screen.cost_nonneg hu h.price h.probe)
    (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans h.large)) (sqrt_nonneg _))

include h hc hr in
theorem compare {f : ℝ → ℝ} {G : Point 2 → ℝ} {Y : Lp ℝ 2 Q.toMeasure}
    (v : Split.Reading hu A T f) (hf : Bound d κ (f ∘ axis)) (hG : ContDiff ℝ ∞ G)
    (hg : Upper d A G) (hy : Density.Bulk hu G Y)
    (hx : radius x ≤ 2) (he : ∀ y, radius (y-x) ≤ 2*gap s → radial d T f y = G y) :
    |profile v.φ ε x - atField Y (reading hu (sample h.probe x))| ≤ leak hu κ T ε C := by
  rw [Mean.profile_read v.law h.probe]
  have hF : ContDiff ℝ ∞ (radial d T f) :=
    (contDiff_const.mul (Sphere.smooth_weight _)).mul hf.smooth
  exact Screen.bound hc hr h.locality h.dim h.scale (gap_pos h.width) h.probe h.fit h.price
    (zero_le_one.trans h.large) hF hG (bound hf h.angle h.source.le) hg v.bulk hy
    (near_floor hf h.degree.le h.scale h.ratio h.floor (by linarith only [h.thin]) hx) he

include h hc hr in
theorem front (hcos : |c| ≤ κ) (hx : radius x ≤ 2)
    (v : Split.Reading hu A T (bridge d c s)) (w : Split.Reading hu A T (cap d c)) :
    |profile v.φ ε x - profile w.φ ε x| ≤ leak hu κ T ε C := by
  rw [Mean.profile_read w.law h.probe]
  exact compare hc hr h v (bridge_bound h.degree.le h.angle hcos _)
    ((Radial.regular_cap (hcos.trans_lt h.angle) _).smooth _ _)
    (bound (cap_bound h.degree.le h.angle hcos) h.angle h.source.le)
    w.bulk hx (fun y hy => near_cap h.width hx y hy _ _ _)

variable (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

local notation "U₀" => (T • Local.uniform hu hz : Lp ℝ 2 Q.toMeasure)

include h hc hr in
theorem far (hcos : |c| ≤ κ) (hx : radius x ≤ 2) (hz' : 3*s ≤ axis x)
    (v : Split.Reading hu A T (shape d c s)) :
    |profile v.φ ε x - atField U₀ (reading hu (sample h.probe x))| ≤ leak hu κ T ε C :=
  compare hc hr h v (reverse_bound h.degree.le h.angle hcos _)
    (contDiff_const.mul (Sphere.smooth_weight _)) (constant_upper d h.angle h.source.le)
    (Local.uniform_bulk hu hz h.dim h.source.le) hx (fun y hy => far_constant h.width hz' y hy _ _ _)

include h hc hr in
theorem localize (hcos : |c| ≤ κ) (hx : radius x ≤ 2) (hz' : |axis x| ≤ 3*s)
    (v : Split.Reading hu A T (shape d c s)) :
    let f := change Δ T (hcos.trans_lt h.angle) h.width x
    |profile v.φ ε x - atField (U₀ + reading hu f) (reading hu (sample h.probe x))| ≤
      leak hu κ T ε C := by
  intro f
  have hf := change_small h.degree h.source (hcos.trans_lt h.angle) h.width h.thin hz'
  have hb : T + odd Δ T (2*s) ≤ A := by
    linarith only [h.fit_odd,upper_two d h.angle h.source.le]
  have hg := Local.field_upper (hf.bound h.first.nonneg) h.fit_odd hb
  exact compare hc hr h v (reverse_bound h.degree.le h.angle hcos _)
    (Local.field_smooth _ _ _) hg (Local.perturb hu hz h.dim h.source.le hf.compact hg)
    hx (change_eq _ _ _ _ x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Collar
end
