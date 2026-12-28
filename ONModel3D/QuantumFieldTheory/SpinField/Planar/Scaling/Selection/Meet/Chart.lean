module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Composition
public import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Pass from letters to the magnetic columns at a real stationary endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

variable {ι E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {l : Filter ι} {y : ι → E} {v : ι → F} {w : ι → ℝ} {k N : ℕ}
    {φ : ι → FormalMultilinearSeries ℝ E F} {q : ι → FormalMultilinearSeries ℝ F T}

/-- The linear part of the moving coordinate has a uniformly bounded inverse
on its image. -/
def LowerBound (l : Filter ι) (φ : ι → FormalMultilinearSeries ℝ E F) : Prop :=
  ∃ B > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ B * ‖φ s 1 (fun _ => x)‖

private theorem absorb {x z t C B : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hs : B * C * x ≤ 1/2)
    (he : x ≤ B * (C * (x^2 + t) + z)) : x ≤ 2 * B * (C+1) * (z+t) := by
  linarith only [he, mul_le_mul_of_nonneg_right hs hx,
    mul_nonneg hb ht, mul_nonneg (mul_nonneg hb hc) hz]

private theorem centered_one (h₀ : ∀ s, φ s 0 = 0) (y : ι → E) (s : ι) :
    jet φ 1 y s = φ s 1 (fun _ => y s) := by
  simp only [jet_eq_sum, sum_range_succ, sum_range_zero,
    term, h₀, _root_.zero_apply, zero_add]

/-- A quadratic loss in the letter displacement is absorbed at the origin.
No lower bound on the speed or on either displacement is needed. -/
theorem LowerBound.inverse (hb : LowerBound l φ) (hp : BoundedCoeff l φ)
    (h₀ : ∀ s, φ s 0 = 0) (h : Small l y w) (hk : 1 ≤ k)
    (he : (fun s => jet φ k y s - v s) =O[l] error y w k N) :
    y =O[l] scale v w N := by
  have hq : error y w k N =O[l] error y w 1 N :=
    ((norm_power h.displacement (Nat.succ_le_succ hk)).trans
      (h.power 1 N)).add (h.speed_power 1 N)
  have he' : (fun s => jet φ 1 y s - v s) =O[l] error y w 1 N := by
    have ht := (hp.tail h.displacement hk).trans (h.power 1 N)
    exact ((he.trans hq).sub ht).congr_left fun _ => sub_sub_sub_cancel_left _ _ _
  obtain ⟨B, hB, hb'⟩ := hb
  obtain ⟨C, hC, hC'⟩ := he'.exists_pos
  have hs : Tendsto (fun s => B*C*‖y s‖) l (𝓝 0) := by
    simpa using h.displacement.norm.const_mul (B*C)
  apply IsBigO.of_bound (2 * B * (C+1))
  filter_upwards [hs.eventually_le_const (by norm_num : (0:ℝ) < 1/2), hb',
    hC'.bound, h.error_nonneg 1 N, h.nonneg] with s hu hl hd hh hw
  rw [Real.norm_of_nonneg hh, centered_one h₀] at hd
  rw [scale, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (pow_nonneg hw _))]
  refine absorb (norm_nonneg _) (norm_nonneg _) (pow_nonneg hw _) hB.le hC.le hu ?_
  apply (hl (y s)).trans
  exact mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ (v s)).trans
    (add_le_add_left hd _)) hB.le

/-- Change both independent error terms to the magnetic coordinates. -/
theorem LowerBound.change_error (hb : LowerBound l φ) (hp : BoundedCoeff l φ)
    (h₀ : ∀ s, φ s 0 = 0) (h : Small l y w) (hv : Tendsto v l (𝓝 0)) (hk : 1 ≤ k)
    (he : (fun s => jet φ k y s - v s) =O[l] error y w k N) :
    error y w k N =O[l] error v w k N := by
  have hs : Small l v w := ⟨hv, h.speed, h.nonneg⟩
  have hy := hb.inverse hp h₀ h hk he
  exact ((hy.norm_left.pow (k+1)).trans
    (hs.scale_power le_rfl (Nat.lt_succ_self k))).add (hs.speed_power k N)

/-- Replacing the formal inner substitution by the actual magnetic displacement
pays once for the discarded degrees and once for the coordinate error. -/
theorem BoundedCoeff.substitute (hp : BoundedCoeff l φ) (hq : BoundedCoeff l q)
    (h₀ : ∀ s, φ s 0 = 0) (h : Small l y w) (hv : Tendsto v l (𝓝 0)) (hN : 0 < N)
    (he : (fun s => jet φ k y s - v s) =O[l] error y w k N) :
    (fun s => jet q k v s - jet (fun t => (q t).comp (φ t)) k y s) =O[l] error y w k N := by
  have hφ : Tendsto (jet φ k y) l (𝓝 0) := by
    simpa only [sub_add_cancel, zero_add] using
      (he.trans_tendsto (h.error_zero hN k)).add hv
  have hs := (hq.jet_sub k hφ hv).trans he
  have hc := (hp.compose hq h₀ h.displacement k).trans (h.power k N)
  exact (hc.sub hs).congr_left fun _ => sub_sub_sub_cancel_left _ _ _

/-- The displacement of the stationary point, projected on the same finite
rows as the moving magnetic chart. -/
def offset (P : T →L[ℝ] F) (R : ι → FormalMultilinearSeries ℝ E T)
    (Z : ι → T) (s : ι) := P (Z s - R s 0 (fun _ => 0))

/-- Project the table discrepancy. The centering subtracts the moving
constant term on both sides. -/
theorem projected {R : ι → FormalMultilinearSeries ℝ E T} {Z : ι → T} {P : T →L[ℝ] F}
    (h₀ : ∀ s, φ s 0 = 0)
    (hp : ∀ s i, 0 < i → ∀ x : E, φ s i (fun _ => x) = P (R s i (fun _ => x)))
    (hr : (fun s => jet R k y s - Z s) =O[l] error y w k N) :
    (fun s => jet φ k y s - offset P R Z s) =O[l] error y w k N := by
  refine ((P.isBigO_comp _ l).trans hr).congr_left fun s => ?_
  have hproj : jet φ k y s = P (jet R k y s - R s 0 (fun _ => 0)) := by
    have hz : term R 0 y s = R s 0 (fun _ => 0) := by
      unfold term
      exact congrArg (R s 0) (Subsingleton.elim _ _)
    rw [jet_eq_sum, jet_eq_sum, sum_range_succ', sum_range_succ', hz,
      add_sub_cancel_right, map_sum]
    have hzero : term φ 0 y s = 0 := by rw [term, h₀, _root_.zero_apply]
    rw [hzero, add_zero]
    exact sum_congr rfl fun i _ => hp s (i+1) (Nat.succ_pos i) (y s)
  rw [offset, hproj, ← map_sub, sub_sub_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
