module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A continuous transverse family with spacelike real correlations is stationary on the null axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Transverse

open Set Filter Complex
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Flow (Motion H)} {D : TubeAxis H}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x)
    {x y : H}

variable {ξ : ℝ → H}

include ha

theorem joint (hξ : Continuous ξ) : Continuous fun p : ℝ × ℝ => V p.2 (ξ p.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  have ht : Tendsto (fun r : ℝ × ℝ => (r.2 : ℂ)) (𝓝 p)
      (𝓝[{z : ℂ | 0 ≤ z.im}] (p.2:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.comp continuous_snd).continuousAt.tendsto,
      .of_forall fun r => by simp⟩
  have h := D.tendsto_apply (by simp : 0 ≤ (p.2:ℂ).im) ht
    ((hξ.comp continuous_fst).continuousAt (x := p)).tendsto
  simpa only [ContinuousAt,Function.comp_apply,ha] using h

theorem local_row (hξ : Continuous ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∃ η > (0:ℝ), ∀ a ∈ Icc 0 (4*d), ∀ t : ℝ, |t| < η →
      ‖V t (ξ a) - ξ 0‖ < ε ∧ |(inner ℂ (ξ a) (V t (ξ a))).im| < ε*d/2 := by
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (hξ.continuousAt (x := 0)) ε hε
  let d := r/8
  have hd : 0 < d := by unfold d; positivity
  let U := {p : ℝ × ℝ | ‖V p.2 (ξ p.1) - ξ 0‖ < ε ∧
    |(inner ℂ (ξ p.1) (V p.2 (ξ p.1))).im| < ε*d/2}
  have ho : IsOpen U :=
    (isOpen_lt ((joint ha hξ).sub continuous_const).norm continuous_const).inter
      (isOpen_lt (continuous_im.comp ((hξ.comp continuous_fst).inner (𝕜 := ℂ)
        (joint ha hξ))).abs continuous_const)
  have hi : Icc 0 (4*d) ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨a,t⟩ ⟨ha',ht⟩
    change a ∈ Icc 0 (4*d) at ha'
    change t = 0 at ht
    subst t
    have h := hr' (x := a) (by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ha'.1]
      exact ha'.2.trans_lt (by unfold d; linarith))
    rw [dist_eq_norm] at h
    change ‖V 0 (ξ a) - ξ 0‖ < ε ∧ |(inner ℂ (ξ a) (V 0 (ξ a))).im| < ε*d/2
    rw [V.zero]
    change ‖ξ a - ξ 0‖ < ε ∧ |(inner ℂ (ξ a) (ξ a)).im| < ε*d/2
    refine ⟨h,?_⟩
    rw [inner_self_eq_norm_sq_to_K]
    simpa [sq] using (show 0 < ε*d/2 by positivity)
  obtain ⟨A,B,_,hb,hA,hB,hu⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton ho hi
  obtain ⟨η,hη,hη'⟩ := Metric.isOpen_iff.mp hb 0 (hB (mem_singleton 0))
  refine ⟨d,hd,η,hη,fun a ha' t ht => hu (show (a,t) ∈ A ×ˢ B from ⟨hA ha',hη' ?_⟩)⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht

omit ha in
theorem grid_space {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (i j : Fin n) (hij : i ≠ j) :
    4*τ ≤ |4*τ*(i.val:ℝ) - 4*τ*(j.val:ℝ)| := by
  rw [← mul_sub,abs_mul,abs_of_pos (show 0 < 4*τ by positivity)]
  apply le_mul_of_one_le_right (by positivity)
  rcases lt_or_gt_of_ne hij with h|h
  · have h' : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact le_trans (by linarith) (neg_le_abs _)
  · have h' : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact le_trans (by linarith) (le_abs_self _)

variable [CompleteSpace H]

theorem sample (hξ : Continuous ξ)
    (hsep : ∀ a b t : ℝ, 2*|t| < |a-b| → (inner ℂ (ξ a) (V t (ξ b))).im = 0)
    (s : ℝ) : V s (ξ 0) = ξ 0 := by
  refine fixed ha (fun ε hε => ?_) s
  obtain ⟨d,hd,η,hη,hu⟩ := local_row ha hξ hε
  obtain ⟨n,hn⟩ := exists_nat_gt (d/η)
  have hn' : 0 < (n:ℝ) := (div_pos hd hη).trans hn
  let τ := d/n
  have hτ : 0 < τ := div_pos hd hn'
  have ht : τ < η := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hη).mp hn)
  have he : (n:ℝ)*τ=d := mul_div_cancel₀ d hn'.ne'
  let a (i : Fin n) := 4*τ*(i.val:ℝ)
  have hi (i : Fin n) : a i ∈ Icc 0 (4*d) := by
    have hv : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
    unfold a
    refine ⟨by positivity,(mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_⟩
    rw [← he]
    ring
  refine row ha (fun i => ξ (a i)) hd hτ he ?_ ?_ ?_
  · intro i t ht'
    exact (hu (a i) (hi i) t (by rw [abs_of_nonneg ht'.1]; exact ht'.2.trans_lt ht)).1.le
  · intro i t ht'
    exact (hu (a i) (hi i) t (ht'.trans_lt ht)).2.le
  · intro i j h t ht'
    exact hsep _ _ _ ((show 2*|t| < 4*τ by linarith).trans_le (grid_space hτ i j h))

end Transverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
