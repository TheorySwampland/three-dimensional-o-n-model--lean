module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Future
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Split the physical time heat along two null axes. Similarities
of the real groups also intertwine the continued heat operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open UniqueCFT.Diamond
open UniqueCFT.Diamond.Domain (TubeAxis vertical norm_orbit mem_generatorDomain_of_hasDerivAt
  hasDerivAt_energy)
open UniqueCFT.Entropy.Pressure (heat heat_contract)
open UniqueCFT.GNS.Spectrum (closed_energy tendsto_orbit_apply)
open Axis.Dilation (Continues)
open Filter Set
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U V : OneParameterUnitaryGroup H} {A B : TubeAxis H} {x y : H} {s t : ℝ}

open UniqueCFT.Geometry.Wedge (Point Translation Motion)
open Axis.Dilation (along along_apply)
variable {C : TubeAxis H} {T : Translation H} {u v : Point}

theorem shift_heat (ha : Continues A (along T u)) (ht : 0 ≤ t) (v : Point) (x : H) :
    heat A t (T.op v x) = T.op v (heat A t x) := by
  have hn (z : H) : ‖T.op v z‖ ≤ ‖z‖ := ((T.iso v).norm_map_of_map_zero (map_zero _) z).le
  refine ((A.upper (T.op v x)).mono (hn x)).unique ((A.upper x).map (T.op v) hn)
    (fun r => ?_) (by simpa using ht : 0 ≤ (vertical t).im)
  rw [ha,along_apply,along_apply]
  have he := T.add (r • u) v
  rw [add_comm,T.add] at he
  exact (DFunLike.congr_fun he x).symm

theorem split_clock (ha : Continues A (along T u)) (hb : Continues B (along T v))
    (hc : Continues C (along T (u+v))) : Split (heat C) (heat A) (heat B) where
  first := branch ha
  second := branch hb
  commute s hs t ht x := by
    refine ((B.upper x).map (heat A s) (heat_contract hs.le)).unique
      ((B.upper (heat A s x)).mono (heat_contract hs.le x)) (fun r => ?_)
      (by simpa using ht.le : 0 ≤ (vertical t).im)
    rw [hb,along_apply,along_apply,shift_heat ha hs.le]
  split t ht x := by
    refine UniqueCFT.Entropy.Pressure.heat_product (fun r y => ?_) ht.le x
    rw [hc,ha,hb,along_apply,along_apply,along_apply,smul_add,T.add]
    rfl

omit [CompleteSpace H] in
theorem motion_heat (W : Motion H)
    (h : ∀ t : ℝ, ∀ x, W (A.act t x) = B.act t (W x)) (hs : 0 ≤ s) (x : H) :
    W (heat A s x) = heat B s (W x) := by
  let P := W.toContinuousLinearEquiv.toContinuousLinearMap
  exact ((A.upper x).map P (fun y => (W.norm_map y).le)).unique
    ((B.upper (W x)).mono (W.norm_map x).le) (fun t => h t x)
    (by simpa using hs : 0 ≤ (vertical s).im)

def speed (A : TubeAxis H) {a : ℝ} (ha : 0 < a) : TubeAxis H where
  act z := A.act (a*z)
  upper x := (A.upper x).scale ha

omit [CompleteSpace H] in
theorem heat_speed (A : TubeAxis H) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    heat (speed A ha) t = heat A (a*t) := by
  change A.act ((a:ℂ)*((t:ℂ)*Complex.I)) = A.act (((a*t:ℝ):ℂ)*Complex.I)
  rw [Complex.ofReal_mul,mul_assoc]

omit [CompleteSpace H] in
theorem dilate_heat (W : Motion H) {a : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, ∀ x, W (A.act t x) = A.act (a*t:ℝ) (W x))
    (hs : 0 ≤ s) (x : H) : W (heat A s x) = heat A (a*s) (W x) := by
  rw [← heat_speed A ha]
  refine motion_heat W (fun t y => ?_) hs x
  change W (A.act t y) = A.act ((a:ℂ)*t) (W y)
  rw [← Complex.ofReal_mul,h]

omit [CompleteSpace H] in
theorem boost_heat (W : Motion H) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t : ℝ, ∀ x, W (C.act t x) = A.act (a*t:ℝ) (B.act (b*t:ℝ) (W x)))
    (hs : 0 ≤ s) (x : H) : W (heat C s x) = heat A (a*s) (heat B (b*s) (W x)) := by
  rw [← heat_speed A ha,← heat_speed B hb]
  let P := W.toContinuousLinearEquiv.toContinuousLinearMap
  refine ((C.upper x).map P (fun y => (W.norm_map y).le)).unique
    (((speed A ha).product ((speed B hb).upper (W x))).mono (W.norm_map x).le)
    (fun t => ?_) (by simpa using hs : 0 ≤ (vertical s).im)
  change W (C.act t x) = A.act ((a:ℂ)*t) (B.act ((b:ℂ)*t) (W x))
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,h]

theorem along_difference (ha : Continues A (along T u)) (hb : Continues B (along T v))
    (hx : x ∈ domain (heat A)) (hy : x ∈ domain (heat B)) :
    HasDerivAt (fun t : ℝ => T.op (t • (u-v)) x)
      (Complex.I • (generator (heat A) x - generator (heat B) x)) 0 := by
  refine (difference_derivative ha hb hx hy).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [along_apply,along_apply,neg_smul,smul_sub,sub_eq_add_neg,T.add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
