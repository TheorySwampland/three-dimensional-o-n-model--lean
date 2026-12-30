module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Raise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! On the radial basis the time heat, the conjugate heat, and
the true dilation all have strong right derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

open Ray (bend reverse lower raise)

def dual (J : Conjugation H) (p : ℝ → H →L[ℂ] H) (t : ℝ) := J.push (p t)

def stretch (l : Flow (Motion H)) (t : ℝ) : H →L[ℂ] H :=
  (l (log (1+t))).toContinuousLinearEquiv.toContinuousLinearMap

def shrink (l : Flow (Motion H)) (t : ℝ) : H →L[ℂ] H :=
  (l (-log (1+t))).toContinuousLinearEquiv.toContinuousLinearMap

omit [CompleteSpace H] in
theorem shrink_stretch (t : ℝ) (x : H) : shrink l t (stretch l t x) = x := by
  change l (-log (1+t)) (l (log (1+t)) x) = x
  rw [Heats.dilate_add, neg_add_cancel, l.zero]
  rfl

variable (hh : Heats J l p)
include hh

omit [CompleteSpace H] in
theorem initial_heat : Initial p :=
  ⟨fun _ ht => hh.contract _ ht.le,hh.strong⟩

omit [CompleteSpace H] in
theorem initial_dual : Initial (dual J p) where
  contract t ht x := by
    rw [dual, J.push_apply, J.act.norm_map]
    exact (hh.contract t ht.le _).trans_eq (J.act.norm_map _)
  strong x := by
    simpa only [Function.comp_def, dual, J.push_apply, J.twice] using
      (J.act.continuous.tendsto _).comp (hh.strong (J.act x))

omit [CompleteSpace H] in
theorem initial_stretch : Initial (stretch l) where
  contract _ _ x := ((l _).norm_map x).le
  strong x := by
    have hc : ContinuousAt (fun t : ℝ => log (1+t)) 0 :=
      ContinuousAt.log (by fun_prop) (by norm_num)
    have he := ((hh.dilation x).tendsto _).comp (hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
    simp only [Function.comp_def, add_zero, Real.log_one, l.zero] at he
    exact he

omit [CompleteSpace H] in
theorem initial_shrink : Initial (shrink l) where
  contract _ _ x := ((l _).norm_map x).le
  strong x := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h := tendsto_iff_norm_sub_tendsto_zero.mp ((initial_stretch hh).strong x)
    refine h.congr fun t => ?_
    rw [← (l (-log (1+t))).norm_map (stretch l t x - x), map_sub]
    change ‖shrink l t (stretch l t x) - shrink l t x‖ = _
    rw [shrink_stretch, norm_sub_rev]

omit [CompleteSpace H] in
theorem initial_reverse : Initial (reverse J l p) :=
  (initial_dual hh).combine (initial_shrink hh)

omit [CompleteSpace H] in
theorem reverse_bend (ht : 0 < t) (x : H) :
    reverse J l p (t/2) (bend J l p (t/2) x) = dual J p t x := by
  change J.push (p (t/2)) (shrink l (t/2) (stretch l (t/2) (J.push (p (t/2)) x))) = _
  rw [shrink_stretch, hh.push_add (by positivity) (by positivity), add_halves]
  rfl

variable (hs : Levels (unitRadial J l p))
include hs

theorem dual_rate (hx : x ∈ layer T d) :
    Rate (dual J p) x ((1/2:ℝ) • (lower J l p d x + raise J l p d x) - d • x) := by
  have ha : Rate (bend J l p) x (lower J l p d x - d • x) := Ray.bend_slope hh hs hx
  have hb : Rate (reverse J l p) x (raise J l p d x - d • x) := Ray.reverse_slope hh hs hx
  have hv := (hb.product ha (initial_reverse hh)).half
  rw [show (1/2:ℝ) • (lower J l p d x + raise J l p d x) - d • x =
    (1/2:ℝ) • ((raise J l p d x - d • x) + (lower J l p d x - d • x)) by module]
  refine hv.congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact reverse_bend hh ht x

theorem stretch_rate (hx : x ∈ layer T d) :
    Rate (stretch l) x ((1/2:ℝ) • (lower J l p d x - raise J l p d x)) := by
  have ha : Rate (bend J l p) x (lower J l p d x - d • x) := Ray.bend_slope hh hs hx
  rw [show (1/2:ℝ) • (lower J l p d x - raise J l p d x) =
      (lower J l p d x - d • x) -
        ((1/2:ℝ) • (lower J l p d x + raise J l p d x) - d • x) by module]
  exact ha.recover (dual_rate hh hs hx) (initial_stretch hh) (fun _ _ => rfl)

theorem shrink_rate (hx : x ∈ layer T d) :
    Rate (shrink l) x (-((1/2:ℝ) • (lower J l p d x - raise J l p d x))) := by
  have h : Rate (fun _ => ContinuousLinearMap.id ℂ H) x 0 := by
    unfold Rate
    simp
  rw [← zero_sub]
  exact h.recover (stretch_rate hh hs hx) (initial_shrink hh)
    (fun t _ => (shrink_stretch t x).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
