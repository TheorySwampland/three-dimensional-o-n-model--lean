module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Every limiting word difference is smooth. The value word
extends the original grids with fast convergence at their sites,
and the extension is unique on the prescribed open set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid

open Filter Finset Metric Set
open scoped Topology ContDiff

variable {I E : Type} [DecidableEq I] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {b : ℕ} {U : Set (I → ℝ)} {F : ℕ → (I → ℤ) → E}

theorem limit_contDiffOn (hb : 1 < b) (hU : IsOpen U) (hF : Estimates b U F) (w : List I) :
    ContDiffOn ℝ ∞ (limit b F w) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing w with
  | zero => exact contDiffOn_zero.mpr (limit_continuousOn hb hU hF w)
  | succ n ih =>
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_apply hU.uniqueDiffOn).mpr
      ⟨fun x hx => (limit_hasFDerivAt hb hU hF w hx).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    intro v
    have h : ContDiffOn ℝ n (fun x => ∑ i, v i • limit b F (i :: w) x) U :=
      ContDiffOn.sum (fun i _ => (ih (i :: w)).const_smul (v i))
    refine h.congr fun x hx => ?_
    rw [(limit_hasFDerivAt hb hU hF w hx).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn x hx),
      gradient_apply]

theorem limit_grid_error_real (hb : 1 < b) (hU : IsOpen U) (hF : Estimates b U F)
    {K : Set (I → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) {P : ℝ} (hP : 0 < P) :
    ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ z, point b k z ∈ K →
      ‖limit b F [] (point b k z)-F k z‖ ≤ C*(mesh b k)^P := by
  obtain ⟨n,hn⟩ := exists_nat_ge P
  have hn₀ : 0 < n := Nat.cast_pos.mp (hP.trans_le hn)
  obtain ⟨C,hC,h⟩ := limit_grid_error hb hU hF hK hKU hn₀
  refine ⟨C,hC,h.mono fun k hk z hz => (hk z hz).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  have hb' : (1:ℝ) ≤ b := Nat.one_le_cast.mpr hb.le
  have hmesh : mesh b k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb')
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (mesh_pos (zero_lt_one.trans hb) k) hmesh hn

theorem limit_unique (hb : 1 < b) (hU : IsOpen U) (hF : Estimates b U F)
    {g : (I → ℝ) → E} (hg : ContinuousOn g U)
    (hgrid : ∀ K : Set (I → ℝ), IsCompact K → K ⊆ U →
      ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ z, point b k z ∈ K →
        ‖g (point b k z)-F k z‖ ≤ C*mesh b k) :
    EqOn g (limit b F []) U := by
  intro x hx
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU x hx
  let K := closedBall x (R/2)
  have hK : K ⊆ U := fun y hy => hRU
    (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (half_lt_self hR)))
  have hc : IsCompact K := isCompact_closedBall ..
  obtain ⟨C,_,hC⟩ := hgrid K hc hK
  obtain ⟨D,_,hD⟩ := limit_grid_error hb hU hF hc hK Nat.zero_lt_one
  let y (k : ℕ) := point b k (snap b k x)
  have ht : Tendsto y atTop (𝓝 x) := point_snap_tendsto hb x
  have hgc := ((hg x hx).continuousAt (hU.mem_nhds hx)).tendsto.comp ht
  have hlc := (((limit_continuousOn hb hU hF []) x hx).continuousAt (hU.mem_nhds hx)).tendsto.comp ht
  have hm := (tendsto_mesh hb).eventually_lt_const (half_pos hR)
  have he : ∀ᶠ k in atTop, ‖g (y k)-limit b F [] (y k)‖ ≤ (C+D)*mesh b k := by
    filter_upwards [hC,hD,hm] with k hc hd hm
    have hy : y k ∈ K := mem_closedBall.mpr
      ((point_snap_dist (zero_lt_one.trans hb) k x).trans hm.le)
    have ec := hc (snap b k x) hy
    have ed := hd (snap b k x) hy
    have ht' : ‖g (y k)-limit b F [] (y k)‖ ≤
        ‖g (y k)-F k (snap b k x)‖+‖F k (snap b k x)-limit b F [] (y k)‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (g (y k)) (F k (snap b k x)) (limit b F [] (y k))
    rw [norm_sub_rev (F k (snap b k x))] at ht'
    exact ht'.trans ((add_le_add ec (by simpa only [pow_one] using ed)).trans_eq (by rw [add_mul]))
  have hz : Tendsto (fun k => (C+D)*mesh b k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_mesh hb).const_mul (C+D)
  have h0 : ‖g x-limit b F [] x‖ ≤ 0 := le_of_tendsto_of_tendsto (hgc.sub hlc).norm hz he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

theorem smooth_extension (hb : 1 < b) (hU : IsOpen U) (hF : Estimates b U F) :
    ∃ g : (I → ℝ) → E, ContDiffOn ℝ ∞ g U ∧
      ∀ K : Set (I → ℝ), IsCompact K → K ⊆ U → ∀ P > (0:ℝ),
        ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ z, point b k z ∈ K →
          ‖g (point b k z)-F k z‖ ≤ C*(mesh b k)^P :=
  ⟨limit b F [],limit_contDiffOn hb hU hF [],fun _ hK hKU _ hP =>
    limit_grid_error_real hb hU hF hK hKU hP⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid
end
