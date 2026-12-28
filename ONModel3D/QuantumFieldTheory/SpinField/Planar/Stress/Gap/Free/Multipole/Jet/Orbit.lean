module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Stream
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The radial differential equation for a scaled magnetic insertion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]


variable {F : Section W H} {A : Action W} {δ d : ℝ} {x : W} {z : Point 2}

private theorem velocity (hb : Balanced A δ F) (ha : A.Law)
    (hp : A.Primary d x) (j : ℕ) (hz : radius z = 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    ∃ v, HasDerivAt (fun t => inc F (stream F j x z t)) v r ∧
      r • v = inc F ((onRange F A δ).D (stream F j x z r)) -
        (d+δ-j) • inc F (stream F j x z r) := by
  have hg := good_smul hz hr
  have h := (diff F x hg).hasFDerivAt.comp_hasDerivAt r (tangent z r)
  refine ⟨_,((hasDerivAt_id' r).pow j).smul h,?_⟩
  have he : r * (j * r^(j-1)) = (j:ℝ) * r^j := by
    cases j
    · simp
    simp only [Nat.add_sub_cancel,pow_succ]
    ring
  have hD : inc F ((onRange F A δ).D (atom F (r • z) x)) =
      d • F.val x (r • z) + r • fderiv ℝ (F.val x) (r • z) z + δ • F.val x (r • z) := by
    simpa only [hp.eigen,map_smul,Pi.smul_apply] using! hb.atom_D ha x hg
  have hav (q : Point 2) : inc F (atom F q x) = F.val x q := rfl
  change r • (r^j • fderiv ℝ (F.val x) (r • z) z +
    (j * r^(j-1) * 1 : ℝ) • F.val x (r • z)) = _
  simp only [stream,map_smul,hD,hav,mul_one,smul_add,smul_smul,he]
  module

theorem Balanced.orbit (hb : Balanced A δ F) (ha : A.Law)
    (hp : A.Primary d x) (j : ℕ) (hz : radius z = 1) :
    Ray.Orbit (onRange F A δ) (inc F) (d+δ-j) (stream F j x z) := by
  refine ⟨fun _ hw _ hr => hb.smooth_word ha j x hz hw hr,?_⟩
  intro y r hr
  obtain ⟨v,hv,h⟩ := velocity hb ha hp j hz hr
  have hd := hv.inner ℝ (hasDerivAt_const r (inc F y))
  simp only [LinearIsometry.inner_map_map,inner_zero_right,zero_add] at hd
  refine hd.congr_deriv ((eq_div_iff hr.1.ne').mpr ?_)
  rw [mul_comm,← real_inner_smul_left,h,inner_sub_left,real_inner_smul_left,
    LinearIsometry.inner_map_map,LinearIsometry.inner_map_map]
  exact congrArg (· - (d+δ-j)*⟪stream F j x z r,y⟫_ℝ)
    (show ⟪(onRange F A δ).D (stream F j x z r),y⟫_ℝ = _ from
      hb.radial.symmetric (hb.law ha) _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
