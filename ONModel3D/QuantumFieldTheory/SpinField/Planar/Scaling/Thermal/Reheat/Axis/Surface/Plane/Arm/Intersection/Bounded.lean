module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection.Wide
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Bounded
import Mathlib.Tactic.FieldSimp

/-! Truncate common coefficients in the conditional product norm
of the thermal rows. The cutoff functions themselves use only the
common digits and are independent of the temperature. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection

open Critical (Spacing)
open Filter
open Equator.Loop.Time.Light
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane.Hole (Reading)
open Law (Words root)
open Planar.Recovery.Plane.Arm.Intersection (span_map upgrade cut_weak low high part low_bound
  high_bound part_bound high_outside part_outside)
open scoped Topology InnerProductSpace

variable {β : ℕ → Length.Band} {V : Ultrafilter Index} {a : ℕ → Spacing}
    {X Y : Set ℂ} {hd : Disjoint X Y}

private theorem cut_common {ξ : Ultra.sections Wave.Layer} {c : Coeff}
    (hc : ∀ᶠ p in V, ignores a (X ∪ Y) p (c p) ∧ ∀ w, ξ.val p w = c p w * (root β a X Y hd).val p w) (n : ℕ) :
    Law.op V (low c n) (low_bound c n) (Ultra.vector V ξ) ∈ Submodule.span ℂ (common β V a X Y hd) := by
  let R := Ultra.vector V (root β a X Y hd)
  have hi := hc.mono fun _ h => h.1
  have h₁ : Law.op V (part c n Complex.re) (part_bound c n Complex.abs_re_le_norm) R ∈ common β V a X Y hd :=
    ⟨_, _, part_outside n hi _, rfl⟩
  have h₂ : Law.op V (part c n Complex.im) (part_bound c n Complex.abs_im_le_norm) R ∈ common β V a X Y hd :=
    ⟨_, _, part_outside n hi _, rfl⟩
  have he : Law.op V (low c n) (low_bound c n) (Ultra.vector V ξ) =
      ((n:ℂ)+1) • Law.op V (part c n Complex.re) (part_bound c n Complex.abs_re_le_norm) R +
        (((n:ℂ)+1) * Complex.I) • Law.op V (part c n Complex.im) (part_bound c n Complex.abs_im_le_norm) R := by
    unfold R Law.op
    rw [Ultra.operator_vector, Ultra.operator_vector, Ultra.operator_vector,
      ← (Ultra.vector V).map_smul, ← (Ultra.vector V).map_smul, ← (Ultra.vector V).map_add]
    refine Ultra.vector_eq V (hc.mono fun p hp => PiLp.ext fun w => ?_)
    change (Law.row (low c n) p (ξ.val p)).ofLp w =
      ((n:ℂ)+1) * (Law.row (part c n Complex.re) p ((root β a X Y hd).val p)).ofLp w +
        (((n:ℂ)+1) * Complex.I) * (Law.row (part c n Complex.im) p ((root β a X Y hd).val p)).ofLp w
    rw [Law.row_apply, Law.row_apply, Law.row_apply, hp.2 w]
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    simp only [part, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one]
    nth_rw 1 [← Complex.re_add_im (c p w)]
    field_simp
  rw [he]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span h₁))
    (Submodule.smul_mem _ _ (Submodule.subset_span h₂))

private theorem high_root {ξ : Ultra.sections Wave.Layer} {c : Coeff}
    (hc : ∀ᶠ p in V, ∀ w, ξ.val p w = c p w * (root β a X Y hd).val p w) (n : ℕ) :
    ‖Law.op V (high c n) (high_bound c n) (Ultra.vector V (root β a X Y hd))‖ ≤
      ‖Ultra.vector V ξ‖ * (1/((n:ℝ)+1)) := by
  have hn : (0:ℝ) < n+1 := by positivity
  unfold Law.op
  rw [Ultra.operator_vector]
  refine le_of_tendsto_of_tendsto (Ultra.norm_vector V _) ((Ultra.norm_vector V ξ).mul_const _) ?_
  filter_upwards [hc] with p hp
  change ‖Law.row (high c n) p ((root β a X Y hd).val p)‖ ≤ ‖ξ.val p‖ * (1/((n:ℝ)+1))
  rw [mul_one_div, le_div_iff₀ hn]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  change ‖(Law.row (high c n) p ((root β a X Y hd).val p)).ofLp w‖^2 * ((n:ℝ)+1)^2 ≤ ‖ξ.val p w‖^2
  rw [Law.row_apply, hp w, norm_mul, norm_mul, Complex.norm_real, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  unfold high low
  split
  · simp
  · next h => simpa using (lt_of_not_ge h).le

theorem bounded_of_wide {S T : Set (ℕ → Reading)} {v : H V} (h : v ∈ wide β V a X Y hd S T)
    (hv : v ∈ closed {x | Controlled β V a X Y hd x}) : v ∈ bounded β V a X Y hd S T := by
  refine upgrade (controlled_all β V a X Y hd S T) ?_ hv h
  rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨_, ⟨b', hb', rfl⟩, _, ⟨ξ, c, hc, rfl⟩, rfl⟩, rfl⟩
  let B := Magnetic.op V b
  let B' := Magnetic.op V b'
  let x := Ultra.vector V ξ
  let L (n : ℕ) := Law.op V (low c n) (low_bound c n)
  let U (n : ℕ) := Law.op V (high c n) (high_bound c n)
  have hsum (n : ℕ) : x - L n x = U n x := by
    unfold x L U Law.op
    rw [Ultra.operator_vector, Ultra.operator_vector, ← map_sub]
    refine congrArg _ (Subtype.ext (funext fun p => PiLp.ext fun w => ?_))
    change ξ.val p w - (Law.row (low c n) p (ξ.val p)).ofLp w = (Law.row (high c n) p (ξ.val p)).ofLp w
    rw [Law.row_apply, Law.row_apply, high, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  have hB (n : ℕ) : Commute (U n) B := Law.op_read V _ _ b
  have hB' (n : ℕ) : Commute (U n) B' := Law.op_read V _ _ b'
  have hmem (n : ℕ) : B (B' (L n x)) ∈ closed (applied (ops V T) (applied (ops V S) (common β V a X Y hd))) := by
    have h' := span_map (T := applied (ops V S) (common β V a X Y hd)) B'
      (fun y hy => Submodule.subset_span ⟨B', ⟨b', hb', rfl⟩, y, hy, rfl⟩) (cut_common hc n)
    exact (Submodule.span ℂ _).le_topologicalClosure
      (span_map (T := applied (ops V T) (applied (ops V S) (common β V a X Y hd))) B
        (fun y hy => Submodule.subset_span ⟨B, ⟨b, hb, rfl⟩, y, hy, rfl⟩) h')
  refine ⟨fun n => B (B' (L n x)), hmem, ⟨‖B‖ * (‖B'‖ * ‖x‖), fun n => ?_⟩, ?_⟩
  · refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((B'.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _))
    exact ((L n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (Law.norm_op V _ _))
  · refine cut_weak (B (B' x)) _ U (fun n => ?_) (fun n => Law.op_self V _ _) ?_
    · rw [← map_sub, ← map_sub, hsum, swap (hB n), swap (hB' n)]
    · rintro s ⟨C, hC⟩
      have hz : Tendsto (fun n : ℕ => |C| * (‖x‖ * (1/((n:ℝ)+1)))) atTop (𝓝 0) := by
        simpa only [mul_zero] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖x‖).const_mul |C|
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
      refine (hC _ (high_bound c n) (high_outside n (hc.mono fun _ h => h.1))).trans ?_
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (high_root (hc.mono fun _ h => h.2) n) (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection
