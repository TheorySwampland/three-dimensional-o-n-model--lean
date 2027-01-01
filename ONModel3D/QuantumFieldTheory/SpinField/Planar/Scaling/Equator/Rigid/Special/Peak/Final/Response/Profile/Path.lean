module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Jet
import Mathlib.Tactic.Positivity

/-! Adding a bounded test variable costs one unit in every positive-order
jet estimate and leaves the zero-order profile unchanged at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Response (Family)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}


def project (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousLinearMap.snd ℝ E ℝ

theorem project_price (hj : 0 < j) (V : Fin j → E × ℝ) (hV : ∀ i, ‖V i‖ ≤ 1)
    (r : E × ℝ) : |iteratedFDeriv ℝ j (project E) r V| ≤ 1 := by
  cases j with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      rw [iteratedFDeriv_one_apply,ContinuousLinearMap.fderiv]
      exact (show |(V 0).2| ≤ ‖V 0‖ from
        Real.norm_eq_abs _ ▸ norm_snd_le (V 0)).trans (hV 0)
    | succ n =>
      rw [iteratedFDeriv_succ_apply_right]
      simp only [ContinuousLinearMap.fderiv,iteratedFDeriv_succ_const]
      simp

theorem path_order (hq : Family q) (g : Response.Signal) (r : E) (V : Fin j → E × ℝ)
    (y : Point 2) :
    iteratedFDeriv ℝ j (fun t => path q g t y) (r,0) V =
      iteratedFDeriv ℝ j (fun t => q t y) r (fun i => (V i).1) +
      iteratedFDeriv ℝ j (project E) (r,0) V * g y := by
  let L := ContinuousLinearMap.fst ℝ E ℝ
  let U := (fun t => q t y) ∘ L
  have hU : ContDiff ℝ ∞ U := (hq.single y).comp L.contDiff
  have hG : ContDiff ℝ ∞ (g y • ⇑(project E)) :=
    contDiff_const.smul (project E).contDiff
  have he : (fun t => path q g t y) = U + g y • ⇑(project E) := by
    funext t; simp [path,U,L,project,mul_comm]
  rw [he,iteratedFDeriv_add_apply (hU.contDiffAt.of_le (by simp))
      (hG.contDiffAt.of_le (by simp)),_root_.add_apply,
    iteratedFDeriv_const_smul_apply ((show ContDiff ℝ ∞ (project E) from (project E).contDiff).contDiffAt.of_le (by simp)),
    _root_.smul_apply,smul_eq_mul,mul_comm (g y)]
  unfold U
  rw [L.iteratedFDeriv_comp_right (hq.single y) _ (by simp)]
  rfl

theorem Jet.path_bound (h : Jet w q r m D) (hq : Family q)
    {g : Response.Signal} (hg : Test B x g) (hB : 1 ≤ B) :
    Jet w (path q g) (r,0) m (D+1) := by
  intro j hj hm V hV
  have hv (i) : ‖(V i).1‖ ≤ 1 := (norm_fst_le _).trans (hV i)
  simp_rw [path_order hq]
  exact local_add (h j hj hm _ hv) (test_mul hg hB (project_price hj V hV (r,0)) w)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem path_zero (q : E → Point 2 → ℝ) (g : Response.Signal) (r : E) :
    path q g (r,0) = q r := by simp [path]

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
