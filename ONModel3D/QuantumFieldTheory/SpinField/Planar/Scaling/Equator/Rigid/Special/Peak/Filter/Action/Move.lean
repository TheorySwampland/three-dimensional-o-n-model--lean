module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Action.Single
import Mathlib.Tactic.Abel

/-! First and mixed derivatives of commuting translations. Mixed
derivatives are compared on differentiable test vectors, without
applying two unbounded operators to arbitrary vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Action

open UniqueCFT.Geometry.Wedge (Point Translation Motion Flow)
open UniqueCFT.GNS.Spectrum (tendsto_orbit_apply)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Axis.Dilation (along along_apply)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Equator.Peak.Wall.Width (output output_injective)
open Filter
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M : Translation H}
    {x y z a b c u₁ v₁ : H} {u v : Point}

def Moves (M : Translation H) (u : Point) (x y : H) : Prop :=
  HasDerivAt (fun t : ℝ => M.op (t • u) x) y 0

namespace Moves

theorem unique (h : Moves M u x y) (h' : Moves M u x z) : y = z :=
  HasDerivAt.unique h h'

theorem sum [CompleteSpace H] (h : Moves M u x y) (h' : Moves M v x z) :
    Moves M (u+v) x (y+z) := by
  unfold Moves at *
  rw [hasDerivAt_iff_tendsto_slope_zero,add_comm y]
  refine ((tendsto_orbit_apply (along M u) h'.tendsto_slope_zero).add
    h.tendsto_slope_zero).congr fun t => ?_
  simp only [zero_add,zero_smul,M.zero,one_apply_eq_self,along_apply,smul_add,M.add,
    mul_apply_eq_comp]
  rw [ContinuousLinearMap.map_smul_of_tower,map_sub,← smul_add,sub_add_sub_cancel]

theorem scale (h : Moves M u x y) (r : ℝ) : Moves M (r • u) x (r • y) := by
  unfold Moves at *
  have hz := h.scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).mul_const r) (zero_mul r).symm
  simpa only [Function.comp_def,one_mul,smul_smul] using! hz

theorem transport (h : Moves M v x y) (u : Point) : Moves M v (M.op u x) (M.op u y) := by
  unfold Moves at *
  refine ((M.op u).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt 0 h).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  have he := M.add (t • v) u
  rw [add_comm,M.add] at he
  exact (DFunLike.congr_fun he x).symm

theorem skew (h : Moves M u x y) (h' : Moves M u z a) :
    ⟪x,a⟫_ℂ = -⟪y,z⟫_ℂ := by
  unfold Moves at h h'
  have hv := HasDerivAt.inner ℂ h h'
  have he (t : ℝ) : ⟪M.op (t • u) x,M.op (t • u) z⟫_ℂ = ⟪x,z⟫_ℂ :=
    (LinearIsometry.mk (M.op (t • u)).toLinearMap
      (fun b => (M.iso _).norm_map_of_map_zero (map_zero _) b)).inner_map_map x z
  have hz := hv.unique ((hasDerivAt_const (0:ℝ) ⟪x,z⟫_ℂ).congr_of_eventuallyEq
    (Eventually.of_forall he))
  simp only [zero_smul,M.zero,one_apply_eq_self] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem mixed (h : Moves M u x u₁) (h' : Moves M v x v₁)
    (ha : Moves M u v₁ a) (hb : Moves M v u₁ b) (hz : Moves M v z c) :
    ⟪z,a⟫_ℂ = ⟪z,b⟫_ℂ := by
  have h₁ := HasDerivAt.inner ℂ (hasDerivAt_const (0:ℝ) z) ha
  have h₂ := (HasDerivAt.inner ℂ (hasDerivAt_const (0:ℝ) c) h).neg
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    hz.skew (h'.transport (t • u))))
  rw [hz.skew hb]
  simpa only [inner_zero_left,add_zero] using he

end Moves

variable {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {d r : ℝ}
local notation "T" => unitRadial J l p

def Along (M : Translation H) (J : Conjugation H) (l : Flow (Motion H))
    (p : ℝ → H →L[ℂ] H) (u : Point) (A : Pair (unitRadial J l p)) : Prop :=
  ∀ {d x}, x ∈ layer (unitRadial J l p) d → ∀ s > 0,
    Moves M u (output J l p s x) (s⁻¹ • output J l p s (A.up x))

namespace Along

variable {A B C : Pair (unitRadial J l p)}

theorem one (h : Along M J l p u A) (hx : x ∈ layer T d) :
    Moves M u (output J l p 1 x) (output J l p 1 (A.up x)) := by
  simpa only [inv_one,one_smul] using h hx 1 one_pos

theorem commute (hh : Heats J l p) (ha : Along M J l p u A) (hb : Along M J l p v B)
    (hx : x ∈ layer T d) : A.up (B.up x) = B.up (A.up x) := by
  apply output_injective hh 1
  rw [← sub_eq_zero,← inner_self_eq_zero (𝕜 := ℂ)]
  have hv := (layer T (d+1+1)).sub_mem (A.grade (B.grade hx)) (B.grade (A.grade hx))
  have he := (ha.one hx).mixed (hb.one hx) (ha.one (B.grade hx)) (hb.one (A.grade hx)) (hb.one hv)
  rw [← Ray.plane_apply,map_sub,Ray.plane_apply,Ray.plane_apply] at he
  rw [inner_sub_right,he,sub_self]

theorem combination [CompleteSpace H] (hh : Heats J l p)
    (ha : Along M J l p u A) (hb : Along M J l p v B) (hc : Along M J l p (r • (u+v)) C)
    (hx : x ∈ layer T d) : C.up x = r • (A.up x+B.up x) := by
  apply output_injective hh 1
  have he := (hc.one hx).unique (((ha.one hx).sum (hb.one hx)).scale r)
  simpa only [← Ray.plane_apply,ContinuousLinearMap.map_smul_of_tower,map_add] using he

end Along

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Action
end
