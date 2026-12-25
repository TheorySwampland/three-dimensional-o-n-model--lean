module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Attach
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Source
import ONModel3D.StatisticalMechanics.PhaseDiagram.Fourier
import Mathlib.Tactic.Linarith

/-! The rotation of the plane of the field bounds the total transverse spin of
the pendants, critical-state/work/moderate.md, section one, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [Fintype T] {a b : Fin N}


theorem planar_eq (hab : a ≠ b) (t : Spin N) :
    planar a b t = 1 - ∑ k ∈ (Finset.univ.erase a).erase b, t.val k ^ 2 := by
  have h := Periodic.sum_coordinate_sq t.val
  rw [norm_eq_of_mem_sphere, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)] at h
  rw [planar]
  linarith

theorem planar_le_one (hab : a ≠ b) (t : Spin N) : planar a b t ≤ 1 := by
  rw [planar_eq hab]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem planar_turn (hab : a ≠ b) {I : Type} (r : I → ℝ) (t : ℝ) (σ : I → Spin N) (i : I) :
    planar a b (turn b a r t σ i) = planar a b (σ i) := by
  rw [planar_eq hab, planar_eq hab]
  refine congrArg (1 - ·) (Finset.sum_congr rfl fun k hk => ?_)
  have h := Finset.mem_erase.mp hk
  rw [turn_other h.1 (Finset.mem_erase.mp h.2).1]

variable [AddCommGroup T] (β : ℝ) (p : Site →+ T) (s : ℝ) {h : ℝ}

/-- The sum of one coordinate over the pendants. -/
def bulk (b : Fin N) (σ : Vertex T → Spin N) : ℝ := ∑ x, (σ (.inr x)).val b

omit [AddCommGroup T] in
theorem continuous_bulk (b : Fin N) : Continuous (bulk (T := T) b) :=
  continuous_finsetSum _ fun x _ => (continuous_value b).comp (continuous_apply (Sum.inr x))

theorem mean_bulk_sq_le (hab : a ≠ b) (hh : 0 < h) :
    h * mean (pendantAction (N := N) β p a b s h) (fun σ => bulk b σ ^ 2) ≤ Fintype.card T := by
  let f : Vertex T → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  let U (σ : Vertex T → Spin N) : ℝ := s * ∑ x, planar a b (σ (.inr x))
  have hf (j : Fin N) : projection f j = bulk j := by
    funext σ
    simp [projection, f, bulk, Fintype.sum_sum_type]
  have hU : Fixed b a U := fun r t σ =>
    congrArg (s * ·) (Finset.sum_congr rfl fun x _ => planar_turn hab r t σ _)
  have he : pendantAction (N := N) β p a b s h =
      LayerBridge.Capacity.field source (sink p) (strength β) a f f h 0 U := by
    funext σ
    simp only [pendantAction, LayerBridge.Capacity.field, hf, U, bulk]
    ring
  have hd := changes_global source (sink p) (strength β) hab.symm f f h 0 hU
  rw [← he] at hd
  simp only [hf, zero_mul, add_zero] at hd
  have hv := changes_transverse hab.symm (fun _ => 1) f
  simp only [one_mul] at hv
  rw [show projection (fun i => f i) a = bulk a from hf a, hf b] at hv
  have hH := continuous_pendantAction (N := N) β p a b s h
  have hB := continuous_bulk (N := N) (T := T) b
  have h0 := mean_derivative_zero hH (hB.const_mul h) hd
  have h1 := change_mean hH (hB.const_mul h) hB (continuous_bulk a).neg hd hv
  change mean _ (fun σ => -bulk a σ) = _ at h1
  rw [mean_const_mul] at h0
  rw [mean_neg, neg_inj, covariance_scale, covariance, (mul_eq_zero.mp h0).resolve_left hh.ne',
    mul_zero, sub_zero] at h1
  simp only [← sq] at h1
  rw [← h1]
  refine mean_le hH (continuous_bulk a) fun σ => ?_
  refine (Finset.sum_le_sum fun x _ => (le_abs_self _).trans (abs_value_le a _)).trans ?_
  simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
