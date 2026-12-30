module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Boost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Antiunitary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Commute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport the time relation to a wedge. A disk reflection
preserving the wedge changes its boost to the reciprocal boost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open UniqueCFT.Geometry.Wedge (Point Translation Motion boost conjugate)
open UniqueCFT.Modular.Inclusion (Ground boostAt boostAt_eq)
open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Entropy.Pressure (heat)
open Thermal.Dose.Transport.Physical (inversion scaling disk heats)
open Axis.Dilation (Space Speed Continues along along_apply unit)
open Real (exp log)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {A B : TubeAxis H} {u v : Point} {s t r : ℝ}

open UniqueCFT.Geometry.Wedge (region region_const Net isOpen_region)
open UniqueCFT.Modular (standard modularConjugation_vacuum)
open Thermal.Dose.Transport.Physical (motion_image space_iff disk_standard)
open Axis.MagneticNet.Null (commute_boost translate)
open Axis.Dilation (dilation dilation_translate)

def plusRay : Point := (0,0,1)
def minusRay : Point := (-1,0,0)

theorem ray_sum : plusRay + minusRay = unit := by
  ext <;> simp [plusRay,minusRay,unit]

private theorem boost_coordinate (r t : ℝ) :
    boost r (t • unit) = (r*t) • plusRay + (r⁻¹*t) • minusRay := by
  ext <;> simp [boost,unit,plusRay,minusRay,div_eq_mul_inv]
  ring

private theorem wedge_scale (r : ℝ) (hr : 0 < r) :
    (fun p : Point => r • p) '' region 0 = region 0 := by
  have hm : region 0 = {p : Point | 0 < p.1 ∧ 0 < p.2.2} := region_const 0
  rw [hm]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨mul_pos hr hq.1,mul_pos hr hq.2⟩
  intro hp
  exact ⟨r⁻¹ • p,⟨mul_pos (inv_pos.mpr hr) hp.1,mul_pos (inv_pos.mpr hr) hp.2⟩,
    smul_inv_smul₀ hr.ne' _⟩

variable (S : Space G T V) (h : Speed G T)

local notation "W" => boostAt G.vacuum (G.net.cut 0)

include S in
theorem wedge_dilation (r d : ℝ) (x : H) :
    W r (scaling h d x) = scaling h d (W r x) := by
  have hm : conjugate (dilation h.future d) (G.net.cut 0) = G.net.cut 0 := by
    rw [Net.cut,(h.dilates S).image _ _ (isOpen_region _),wedge_scale _ (Real.exp_pos _)]
  exact (commute_boost ((h.dilates S).vacuum d) hm r x).symm

theorem wedge_flip (hw : (inversion h).image (G.net.cut 0) = G.net.cut 0) (r : ℝ) (x : H) :
    W r⁻¹ ((inversion h).act x) = (inversion h).act (W r x) := by
  have hz : (inversion h).act G.vacuum = G.vacuum :=
    modularConjugation_vacuum (disk_standard h one_pos).1 (disk_standard h one_pos).2
  rw [boostAt_eq G.base,boostAt_eq G.base,Real.log_inv]
  refine (motion_image (inversion h) (S := standard G.base.1 G.base.2)
    (T := standard G.base.1 G.base.2) (fun y => ?_) _ _).symm
  have he := space_iff (inversion h) hz (G.net.cut 0) y
  rwa [hw] at he

include S in
theorem scales_heat (ha : Continues A (along T u)) : ScaledBy (scaling h) (heat A) := by
  intro d s hs x
  refine dilate_heat _ (Real.exp_pos d) (fun t y => ?_) hs.le x
  rw [ha,ha,along_apply,along_apply,← smul_smul]
  exact dilation_translate S h.future d _ y

theorem wedge_heat (ha : Continues A (along T plusRay)) (hb : Continues B (along T minusRay))
    (hr : 0 < r) (hs : 0 < s) (x : H) :
    W r (heat S.clock s x) = heat A (r*s) (heat B (r⁻¹*s) (W r x)) := by
  refine boost_heat _ hr (inv_pos.mpr hr) (fun t y => ?_) hs.le x
  rw [S.clock_continues,ha,hb,along_apply,along_apply,along_apply,
    (translate S.covariant S.fixed S.spectrum).1 r hr,boost_coordinate,T.add]
  rfl

theorem wedge_boosts (hw : (inversion h).image (G.net.cut 0) = G.net.cut 0)
    (ha : Continues A (along T plusRay)) (hb : Continues B (along T minusRay)) :
    Boosts (inversion h) (scaling h) (heat S.clock) (heat A) (heat B) := by
  intro r hr
  refine ⟨W r⁻¹,wedge_dilation S h _,fun s hs x => ?_,fun t ht x => ?_⟩
  · rw [wedge_heat S ha hb (inv_pos.mpr hr) (mul_pos hr hs),
      inv_mul_cancel_left₀ hr.ne',inv_inv]
  simp only [dual,UniqueCFT.Entropy.PulseWord.Algebra.Conjugation.push_apply,
    (inversion h).twice]
  rw [wedge_flip h hw r,wedge_heat S ha hb hr (mul_pos hr ht),
    inv_mul_cancel_left₀ hr.ne',← wedge_flip h hw r⁻¹,inv_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
