module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Hilbert
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Hilbert
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Weak

/-! Weak bounded approximations tested on generators control the intersection of closed spans. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection

open Filter Set
open Scaling.Equator.Loop.Time
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem weak_closed {S : Set H} {f : ℕ → H} {y : H} {C : ℝ}
    (hb : ∀ n, ‖f n‖ ≤ C)
    (h : ∀ s ∈ S, Tendsto (fun n => inner ℂ s (f n)) atTop (𝓝 (inner ℂ s y)))
    {x : H} (hx : x ∈ closed S) :
    Tendsto (fun n => inner ℂ x (f n)) atTop (𝓝 (inner ℂ x y)) := by
  let d (n : ℕ) := f n - y
  have hSpan (u : H) (hu : u ∈ Submodule.span ℂ S) :
      Tendsto (fun n => inner ℂ u (d n)) atTop (𝓝 0) := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      simpa only [d, inner_sub_right, sub_self] using
        (h u hu).sub (tendsto_const_nhds (x := inner ℂ u y))
    | zero => simpa only [inner_zero_left] using (tendsto_const_nhds (x := (0 : ℂ)))
    | add u w _ _ hu hw =>
      simpa only [inner_add_left, add_zero] using hu.add hw
    | smul c u _ hu =>
      simpa only [inner_smul_left, mul_zero] using hu.const_mul ((starRingEnd ℂ) c)
  let D : Set (closed S) := {u | (u : H) ∈ Submodule.span ℂ S}
  have hDense : Dense D := by
    intro u
    apply closure_subtype.mpr
    have hD : (Subtype.val : closed S → H) '' D = (Submodule.span ℂ S : Set H) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hw
        exact ⟨⟨w, (Submodule.span ℂ S).le_topologicalClosure hw⟩, hw, rfl⟩
    rw [hD, ← (Submodule.span ℂ S).topologicalClosure_coe]
    exact u.property
  have hC : 0 ≤ C + ‖y‖ := add_nonneg ((norm_nonneg _).trans (hb 0)) (norm_nonneg _)
  have hd (n : ℕ) : ‖d n‖ ≤ C + ‖y‖ := (norm_sub_le _ _).trans (add_le_add (hb n) le_rfl)
  have hZero := Lower.Far.tendsto_zero_of_dense
    (f := fun n (u : closed S) => inner ℂ (u : H) (d n)) hDense hC (by
      intro n u w
      change ‖inner ℂ (u : H) (d n) - inner ℂ (w : H) (d n)‖ ≤
        (C + ‖y‖) * ‖(u : H) - (w : H)‖
      rw [← inner_sub_left, mul_comm (C + ‖y‖)]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hd n) (norm_nonneg _)))
    (fun u hu => hSpan (u : H) hu) ⟨x, hx⟩
  simpa only [d, inner_sub_right, sub_add_cancel, zero_add] using
    hZero.add (tendsto_const_nhds (x := inner ℂ x y))

/-- The portion of the span of the weak limits lying in the test space is
already in the closed span of the approximating vectors. -/
theorem upgrade [CompleteSpace H] {X Y S : Set H} (hX : X ⊆ S)
    (h : ∀ y ∈ Y, ∃ f : ℕ → H, (∀ n, f n ∈ closed X) ∧ (∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) ∧
      ∀ s ∈ S, Tendsto (fun n => inner ℂ s (f n)) atTop (𝓝 (inner ℂ s y)))
    {v : H} (hv : v ∈ closed S) (hy : v ∈ closed Y) : v ∈ closed X := by
  let K := closed X
  let : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  let p := K.starProjection v
  let r := v - p
  have hp : p ∈ K := (K.orthogonalProjectionOnto v).property
  have hr : r ∈ Kᗮ := K.sub_starProjection_mem_orthogonal v
  have hrS : r ∈ closed S := (closed S).sub_mem hv (closed_mono hX hp)
  have hY : r ∈ (closed Y)ᗮ := by
    apply orthogonal_closed
    intro y hy
    obtain ⟨f, hf, ⟨C, hC⟩, hLim⟩ := h y hy
    have hZero (n : ℕ) : inner ℂ r (f n) = 0 :=
      (Submodule.mem_orthogonal' K r).mp hr (f n) (hf n)
    have hInner : inner ℂ r y = 0 :=
      tendsto_nhds_unique (weak_closed hC hLim hrS)
        (by simpa only [hZero] using (tendsto_const_nhds (x := (0 : ℂ))))
    rw [← inner_conj_symm y r, hInner, map_zero]
  have hvr := (Submodule.mem_orthogonal _ _).mp hY v hy
  have hpr := (Submodule.mem_orthogonal _ _).mp hr p hp
  have hSelf : inner ℂ r r = 0 := by
    change inner ℂ (v - p) r = 0
    rw [inner_sub_left, hvr, hpr, sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hSelf)) ▸ hp

/-- A self-adjoint cutoff whose action vanishes on a test vector changes its
matrix coefficient by a term tending to zero. -/
theorem cut_weak [CompleteSpace H] {S : Set H} (y : H) (f : ℕ → H) (T : ℕ → H →L[ℂ] H)
    (hEq : ∀ n, y - f n = T n y) (hT : ∀ n, IsSelfAdjoint (T n))
    (hSmall : ∀ s ∈ S, Tendsto (fun n => ‖T n s‖) atTop (𝓝 0)) :
    ∀ s ∈ S, Tendsto (fun n => inner ℂ s (f n)) atTop (𝓝 (inner ℂ s y)) := by
  intro s hs
  have hZero : Tendsto (fun n => inner ℂ s (y - f n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun n => ‖T n s‖ * ‖y‖) (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [hEq n, ← ContinuousLinearMap.adjoint_inner_left, (hT n).adjoint_eq]
      exact norm_inner_le_norm _ _
    · simpa only [zero_mul] using (hSmall s hs).mul_const ‖y‖
  simpa only [inner_sub_right, sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := inner ℂ s y)).sub hZero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection
end
