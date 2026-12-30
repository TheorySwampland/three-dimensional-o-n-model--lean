module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Action.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Momentum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The time and horizontal translation blocks have the same
commutator. Their actions on physical plane vectors give the
derivatives in the corresponding lattice directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Action

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion Point Translation)
open UniqueCFT.Diamond.Domain (TubeAxis)
open UniqueCFT.Entropy.Pressure (heat)
open Axis.Dilation (Continues along)
open Cone (bracket bracket_apply Direction rise fall upward downward layer_core)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Equator.Peak.Wall.Width (output)
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p A B : ℝ → H →L[ℂ] H}
    {x y : H} {a d e : ℝ}
local notation "T" => unitRadial J l p

def vertical (hh : Heats J l p) (hs : Levels T) : Pair T where
  up := rise J l p
  down := fall J l p
  grade := Cone.rise_layer hh hs
  lower := Cone.fall_layer hh hs
  pair hx hy := by
    rw [Cone.rise_apply hh hs hx,Cone.fall_apply hh hs hy,Ray.raise_pair]
  diag hx := by
    rw [bracket_apply,Cone.rise_apply hh hs hx,Cone.fall_apply hh hs hx,
      Cone.fall_apply hh hs (Ray.raise_mem _ _),Cone.rise_apply hh hs (Ray.lower_mem _ _),
      Ray.diagonal hh hs hx,add_sub_cancel_left]

def horizontal (h : Direction J l p A B) : Pair T where
  up := Complex.I • upward J p A B
  down := (-Complex.I) • downward J p A B
  grade hx := by
    rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (h.up_layer hx)
  lower hx := by
    rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (h.down_layer hx)
  pair hx hy := by
    have he := congrArg (starRingEnd ℂ) (h.up_pair (layer_core hy) (layer_core hx))
    rw [inner_conj_symm,inner_conj_symm] at he
    rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,
      Complex.conj_I,he]
  diag hx := by
    simp only [bracket_apply,LinearMap.smul_apply,map_smul,smul_smul,neg_mul,mul_neg,
      Complex.I_mul_I,neg_neg,one_smul]
    exact h.horizontal hx

theorem vertical_compatible (h : Direction J l p A B) (hh : Heats J l p) (hs : Levels T) :
    Compatible (vertical hh hs) (horizontal h) where
  commute hx := by
    change rise J l p (Complex.I • upward J p A B _) = Complex.I • upward J p A B (rise J l p _)
    rw [map_smul,h.up_commute (layer_core hx)]
  mixed hx := by
    have hu := h.up_transverse (layer_core hx)
    have hv := h.down_transverse (layer_core hx)
    rw [bracket_apply] at hu hv
    simp only [vertical,horizontal,bracket_apply,LinearMap.smul_apply,map_smul,← smul_sub,hu,hv]
    rw [neg_smul,add_neg_cancel]

theorem vertical_read (hh : Heats J l p) (hs : Levels T) (hx : x ∈ layer T d) (ha : 0 < a) :
    HasDerivAt (fun t : ℝ => t^(-d) • output J l p t x)
      (-(a^(-(d+1))) • output J l p a ((vertical hh hs).up x)) a := by
  change HasDerivAt _ (-(a^(-(d+1))) • output J l p a (rise J l p x)) a
  rw [Cone.rise_apply hh hs hx]
  exact Ray.hasDerivAt_output hh hs hx ha

theorem horizontal_read {M : Translation H} {u v : Point} {C D : TubeAxis H}
    (hc : Continues C (along M u)) (hd : Continues D (along M v))
    (h : Direction J l p (heat C) (heat D)) (hx : x ∈ layer T d) (ha : 0 < a) :
    HasDerivAt (fun t : ℝ => M.op (t • (u-v)) (output J l p a x))
      (a⁻¹ • output J l p a ((horizontal h).up x)) 0 := by
  have hx' := layer_core hx
  have hm := Cone.along_difference hc hd (h.output_domain hx' ha) (h.swap.output_domain hx' ha)
  rw [h.momentum hx' ha] at hm
  refine hm.congr_deriv ?_
  change Complex.I • (a⁻¹ • output J l p a _) =
    a⁻¹ • output J l p a (Complex.I • upward J p (heat C) (heat D) x)
  rw [smul_comm,← Ray.plane_apply,← Ray.plane_apply,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Action
end
