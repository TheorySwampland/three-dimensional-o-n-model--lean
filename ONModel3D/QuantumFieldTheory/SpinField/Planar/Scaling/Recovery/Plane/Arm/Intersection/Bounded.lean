module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Upgrade
import Mathlib.Tactic.FieldSimp

/-! The coefficients on the common record may be taken bounded, for
vectors whose mass on common events is controlled. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection

open Critical (Spacing)
open Filter
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open Law (Words root reference)
open scoped Topology InnerProductSpace

variable {V : Ultrafilter Index} {a : ℕ → Spacing} {X Y : Set ℂ} {hd : Disjoint X Y}

theorem span_map {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {S T : Set K}
    (A : K →L[ℂ] K) (h : ∀ x ∈ S, A x ∈ Submodule.span ℂ T) {x : K} (hx : x ∈ Submodule.span ℂ S) :
    A x ∈ Submodule.span ℂ T :=
  (Submodule.span_le (p := (Submodule.span ℂ T).comap A.toLinearMap)).mpr h hx

section Cut

variable (c : ∀ p : Index, Words p → ℂ) (n : ℕ)

private def low (p : Index) (w : Words p) : ℝ := if ‖c p w‖ ≤ n+1 then 1 else 0

private def high (p : Index) (w : Words p) : ℝ := 1 - low c n p w

private def part (f : ℂ → ℝ) (p : Index) (w : Words p) : ℝ := low c n p w * (f (c p w) / (n+1))

private theorem low_bound (p : Index) (w : Words p) : |low c n p w| ≤ 1 := by
  unfold low
  split <;> simp

private theorem high_bound (p : Index) (w : Words p) : |high c n p w| ≤ 1 := by
  unfold high low
  split <;> simp

private theorem part_bound {f : ℂ → ℝ} (hf : ∀ z, |f z| ≤ ‖z‖) (p : Index) (w : Words p) :
    |part c n f p w| ≤ 1 := by
  have hn : (0:ℝ) < n+1 := by positivity
  unfold part low
  split
  · next h =>
    rw [one_mul, abs_div, abs_of_pos hn, div_le_one hn]
    exact (hf _).trans h
  · simp

variable {c} {D : Set ℂ} (hc : ∀ᶠ p in V, ignores a D p (c p))

include hc in
private theorem high_outside : Law.Outside V a D (high c n) :=
  hc.mono fun p hp x y he => by simp only [high, low, hp x y he]

include hc in
private theorem part_outside (f : ℂ → ℝ) : Law.Outside V a D (part c n f) :=
  hc.mono fun p hp x y he => by simp only [part, low, hp x y he]

end Cut

private theorem cut_common {ξ : Ultra.sections Wave.Layer} {c : Coeff}
    (hc : ∀ᶠ p in V, ignores a (X ∪ Y) p (c p) ∧ ∀ w, ξ.val p w = c p w * (root a X Y hd).val p w) (n : ℕ) :
    Law.op V (low c n) (low_bound c n) (Ultra.vector V ξ) ∈ Submodule.span ℂ (common V a X Y hd) := by
  let R := Ultra.vector V (root a X Y hd)
  have hi := hc.mono fun _ h => h.1
  have h₁ : Law.op V (part c n Complex.re) (part_bound c n Complex.abs_re_le_norm) R ∈ common V a X Y hd :=
    ⟨_, _, part_outside n hi _, rfl⟩
  have h₂ : Law.op V (part c n Complex.im) (part_bound c n Complex.abs_im_le_norm) R ∈ common V a X Y hd :=
    ⟨_, _, part_outside n hi _, rfl⟩
  have he : Law.op V (low c n) (low_bound c n) (Ultra.vector V ξ) =
      ((n:ℂ)+1) • Law.op V (part c n Complex.re) (part_bound c n Complex.abs_re_le_norm) R +
        (((n:ℂ)+1) * Complex.I) • Law.op V (part c n Complex.im) (part_bound c n Complex.abs_im_le_norm) R := by
    unfold R Law.op
    rw [Ultra.operator_vector, Ultra.operator_vector, Ultra.operator_vector,
      ← (Ultra.vector V).map_smul, ← (Ultra.vector V).map_smul, ← (Ultra.vector V).map_add]
    refine Ultra.vector_eq V (hc.mono fun p hp => PiLp.ext fun w => ?_)
    change (Law.row (low c n) p (ξ.val p)).ofLp w =
      ((n:ℂ)+1) * (Law.row (part c n Complex.re) p ((root a X Y hd).val p)).ofLp w +
        (((n:ℂ)+1) * Complex.I) * (Law.row (part c n Complex.im) p ((root a X Y hd).val p)).ofLp w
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
    (hc : ∀ᶠ p in V, ∀ w, ξ.val p w = c p w * (root a X Y hd).val p w) (n : ℕ) :
    ‖Law.op V (high c n) (high_bound c n) (Ultra.vector V (root a X Y hd))‖ ≤
      ‖Ultra.vector V ξ‖ * (1/((n:ℝ)+1)) := by
  have hn : (0:ℝ) < n+1 := by positivity
  unfold Law.op
  rw [Ultra.operator_vector]
  refine le_of_tendsto_of_tendsto (Ultra.norm_vector V _) ((Ultra.norm_vector V ξ).mul_const _) ?_
  filter_upwards [hc] with p hp
  change ‖Law.row (high c n) p ((root a X Y hd).val p)‖ ≤ ‖ξ.val p‖ * (1/((n:ℝ)+1))
  rw [mul_one_div, le_div_iff₀ hn]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  change ‖(Law.row (high c n) p ((root a X Y hd).val p)).ofLp w‖^2 * ((n:ℝ)+1)^2 ≤ ‖ξ.val p w‖^2
  rw [Law.row_apply, hp w, norm_mul, norm_mul, Complex.norm_real, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  unfold high low
  split
  · simp
  · next h => simpa using (lt_of_not_ge h).le

theorem bounded_of_wide {S T : Set (ℕ → Reading)} {v : H V} (h : v ∈ wide V a X Y hd S T)
    (hv : v ∈ closed {x | Controlled V a X Y hd x}) : v ∈ bounded V a X Y hd S T := by
  refine upgrade (controlled_all V a X Y hd S T) ?_ hv h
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
  have hmem (n : ℕ) : B (B' (L n x)) ∈ closed (applied (ops V T) (applied (ops V S) (common V a X Y hd))) := by
    have h' := span_map (T := applied (ops V S) (common V a X Y hd)) B'
      (fun y hy => Submodule.subset_span ⟨B', ⟨b', hb', rfl⟩, y, hy, rfl⟩) (cut_common hc n)
    exact (Submodule.span ℂ _).le_topologicalClosure
      (span_map (T := applied (ops V T) (applied (ops V S) (common V a X Y hd))) B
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection
