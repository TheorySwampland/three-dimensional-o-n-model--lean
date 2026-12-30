module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Drive
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Intertwining for a fixed commutator weight. Uniqueness follows
by differentiating a squared norm and using dissipativity. -/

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

variable {A B : ℝ → H →L[ℂ] H} {K : H →L[ℂ] H}

open Ray (bend)
attribute [local instance] InnerProductSpace.complexToReal

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p))
include hh hs

private theorem uniqueness {f : ℝ → H} (hc : ContinuousOn f (Ici 0)) (hz : f 0 = 0)
    (hv : ∀ t > (0:ℝ), f t ∈ core T)
    (hd : ∀ t > (0:ℝ), HasDerivAt f ((1+t)⁻¹ • drive J l p (f t)) t)
    (ht : 0 ≤ t) : f t = 0 := by
  let g := fun t => ‖f t‖^2
  have ha : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (hc.norm.pow 2) ?_ ?_
    · rw [interior_Ici]
      exact fun t ht => (hd t ht).norm_sq.differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro t ht
    have h₀ : 0 < t := ht
    unfold g
    rw [(hd t ht).norm_sq.deriv,real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (dissipative hh hs (hv t ht)))
  have hl : ‖f t‖^2 ≤ ‖f 0‖^2 := ha (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht
  rw [hz,norm_zero] at hl
  exact norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq hl le_rfl) (norm_nonneg _))

theorem weight_bend (U : Module.End ℂ H) (k : ℝ)
    (hU : ∀ z ∈ core T, U z ∈ core T)
    (hN : ∀ z ∈ core T, bracket (drive J l p) U z = k • U z)
    (hx : x ∈ core T) (ht : 0 ≤ t) :
    bend J l p t (U x) = (1+t)^k • U (bend J l p t x) := by
  obtain ⟨d,hx'⟩ := core_sublevel hx
  obtain ⟨V,hV⟩ := bounded_sublevel hs U d
  let Y (s : ℝ) := bend J l p s x
  let Z (s : ℝ) := bend J l p s (U x)
  let f (s : ℝ) := Z s - (1+s)^k • V (Y s)
  have hy (s : ℝ) (hs' : 0 ≤ s) : Y s ∈ sublevel T d := Ray.bend_sublevel hh hs hx' hs'
  have hc : ContinuousOn f (Ici 0) := by
    have hpow : ContinuousOn (fun s : ℝ => (1+s)^k) (Ici 0) :=
      fun s hs' => (ContinuousAt.rpow_const (by fun_prop) (Or.inl
        (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (show 0 ≤ s from hs'))))).continuousWithinAt
    exact (bend_continuous hh hs (hU x hx)).sub
      (hpow.smul (V.continuous.comp_continuousOn (bend_continuous hh hs hx)))
  have hz : f 0 = 0 := by
    simp only [f,Z,Y,Ray.bend_zero hh,add_zero,Real.one_rpow,one_smul,hV x hx',sub_self]
  have hcore (s : ℝ) (hs' : 0 < s) : f s ∈ core T := by
    rw [show f s = Z s - (1+s)^k • V (Y s) from rfl,hV _ (hy s hs'.le)]
    exact (core T).sub_mem (bend_core hh hs (hU x hx) hs'.le)
      ((core T).smul_of_tower_mem _ (hU _ (sublevel_core (hy s hs'.le))))
  have hd (s : ℝ) (hs' : 0 < s) :
      HasDerivAt f ((1+s)⁻¹ • drive J l p (f s)) s := by
    have hpow := ((hasDerivAt_id' s).const_add 1).rpow_const (p := k) (Or.inl (by positivity))
    have hm := (V.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (bend_derivative hh hs hx hs')
    have hn := hN _ (sublevel_core (hy s hs'.le))
    rw [bracket_apply,sub_eq_iff_eq_add] at hn
    refine ((bend_derivative hh hs (hU x hx) hs').fun_sub (hpow.fun_smul hm)).congr_deriv ?_
    change (1+s)⁻¹ • drive J l p (Z s) -
      ((1+s)^k • V ((1+s)⁻¹ • drive J l p (Y s)) + (1*k*(1+s)^(k-1)) • V (Y s)) =
        (1+s)⁻¹ • drive J l p (Z s - (1+s)^k • V (Y s))
    rw [ContinuousLinearMap.map_smul_of_tower,hV _ (drive_sublevel hh hs (hy s hs'.le)),
      hV _ (hy s hs'.le),map_sub,LinearMap.map_smul_of_tower,hn,
      Real.rpow_sub_one (by positivity),div_eq_mul_inv]
    module
  have he := uniqueness hh hs hc hz hcore hd ht
  rw [show f t = Z t - (1+t)^k • V (Y t) from rfl,hV _ (hy t ht)] at he
  exact sub_eq_zero.mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
