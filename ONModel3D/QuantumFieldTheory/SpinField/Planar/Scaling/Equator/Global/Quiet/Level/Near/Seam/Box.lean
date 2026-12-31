module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Seam.Chart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds in the regular chart, including the Lipschitz
constant of the derivative in the middle coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Seam

open Critical.Interaction (radius)
open Real Set Filter
open Radial (factor z u w den)
open Split (face smoothPart)
open Collar (shape)
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {d c κ s t y r r' K : ℝ} {f : ℝ → ℝ}

abbrev Triple := ℝ × ℝ × ℝ

def box (κ : ℝ) : Set Triple := Icc 0 2 ×ˢ Icc (-κ) κ ×ˢ Icc 0 3

def middle (d : ℝ) (p : Triple) := fderiv ℝ (chart d) p (0,1,0)

theorem box_mem (hr : r ∈ Icc (0:ℝ) 2) (ht : |t| ≤ κ) (hy : y ∈ Icc (0:ℝ) 3) :
    (r,t,y) ∈ box κ := ⟨hr,abs_le.mp ht,hy⟩

theorem box_compact (κ : ℝ) : IsCompact (box κ) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem box_convex (κ : ℝ) : Convex ℝ (box κ) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

theorem chart_smooth (hk : κ < 1) {p : Triple} (hp : p ∈ box κ) (d : ℝ) :
    ContDiffAt ℝ ∞ (chart d) p := by
  have hr : ContDiffAt ℝ ∞ (fun p : Triple => p.1) p := contDiffAt_fst
  have ht : ContDiffAt ℝ ∞ (fun p : Triple => p.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
  have hy : ContDiffAt ℝ ∞ (fun p : Triple => p.2.2) p := contDiffAt_snd.comp p contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (fun p : Triple => den p.1) p :=
    contDiffAt_const.add ((hr.pow 2).div_const 4)
  have hu : ContDiffAt ℝ ∞ (fun p : Triple => u p.1) p :=
    hr.mul (hd.inv (Radial.den_pos _).ne')
  have h₁ : 1+u p.1 ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp.1.1 (Radial.w_pos _).le)).ne'
  have h₂ : 1-p.2.1 ≠ 0 := (sub_pos.mpr (hp.2.1.2.trans_lt hk)).ne'
  have hg : ContDiffAt ℝ ∞ (fun p : Triple => power d p.2.1) p :=
    (contDiffAt_const.sub ht).rpow_const_of_ne h₂
  have ha : ContDiffAt ℝ ∞ (fun p : Triple => gate p.2.2) p :=
    gate_smooth.contDiffAt.comp p hy
  have hb : ContDiff ℝ ∞ (deriv gate) :=
    (gate_smooth.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := (1:ℝ)))
  have hc : ContDiffAt ℝ ∞ (fun p : Triple => deriv gate p.2.2) p :=
    hb.contDiffAt.comp p hy
  have hf : ContDiffAt ℝ ∞ (fun p : Triple => factor (d-1) p.1) p :=
    hd.rpow_const_of_ne (Radial.den_pos _).ne'
  exact (hf.div_const _).mul
    (((contDiffAt_const.sub (contDiffAt_const.mul hu)).mul
      (contDiffAt_const.add (ha.mul (hg.sub contDiffAt_const)))).sub
      (((hu.pow 2).div (contDiffAt_const.add hu) h₁).mul
        (((hy.mul hc).mul (hg.sub contDiffAt_const)).add
          (ha.mul (((contDiffAt_const.mul ht).mul hg).div (contDiffAt_const.sub ht) h₂)))))

theorem middle_deriv (hk : κ < 1) (hp : (r,t,y) ∈ box κ) (d : ℝ) :
    HasDerivAt (fun t => chart d (r,t,y)) (middle d (r,t,y)) t :=
  HasFDerivAt.comp_hasDerivAt (l := chart d) (f := fun x => (r,x,y)) t
    ((chart_smooth hk hp d).differentiableAt (by simp)).hasFDerivAt
    ((hasDerivAt_const t r).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)))

structure Uniform (d κ K : ℝ) : Prop where
  pos : 0 < K
  angle : κ < 1
  norm : ∀ p ∈ box κ, |chart d p| ≤ K
  lip : ∀ p ∈ box κ, ∀ q ∈ box κ, |chart d p-chart d q| ≤ K*dist p q
  slope : ∀ p ∈ box κ, ∀ q ∈ box κ, |middle d p-middle d q| ≤ K*dist p q

theorem uniform (d : ℝ) (hk : κ < 1) : ∃ K : ℝ, Uniform d κ K := by
  have h : ContDiffOn ℝ ∞ (chart d) (box κ) :=
    fun _ hp => (chart_smooth hk hp _).contDiffWithinAt
  have h' : ContDiffOn ℝ ∞ (middle d) (box κ) := by
    intro p hp
    exact (((chart_smooth hk hp _).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  obtain ⟨A,hA⟩ := (box_compact κ).exists_bound_of_continuousOn h.continuousOn
  obtain ⟨B,hB⟩ := h.exists_lipschitzOnWith (by simp) (box_convex _) (box_compact _)
  obtain ⟨C,hC⟩ := h'.exists_lipschitzOnWith (by simp) (box_convex _) (box_compact _)
  let K := max (max 1 A) (max (B:ℝ) C)
  refine ⟨K,zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _)),hk,
    fun p hp => ?_,fun p hp q hq => ?_,fun p hp q hq => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hA p hp).trans ((le_max_right _ _).trans (le_max_left _ _))
  · rw [← Real.dist_eq]
    exact (hB.dist_le_mul p hp q hq).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg)
  rw [← Real.dist_eq]
  exact (hC.dist_le_mul p hp q hq).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Seam
end
