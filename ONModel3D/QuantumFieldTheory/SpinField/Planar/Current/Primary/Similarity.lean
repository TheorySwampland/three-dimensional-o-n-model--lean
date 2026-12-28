module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Transport

/-!
# Rotations, translations and dilations

A similarity maps a symmetric magnetic pair to a symmetric pair with
the rotated direction and the scaled width. Its strength changes by the
power which gives each current the dimension two.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] {n : ℕ}
    {ι : Type} [Fintype ι] {r : ℝ} {Q : Frame 2}

open ScalarCurrentKernel (transform dimension)

theorem word_similar (hk : Conformal K Δ) (hQ : Q.transpose * Q = 1) (hr : 0 < r) (b : Point 2)
    (l : ι → Fin 2) {x : ι → Point 2} (hx : Injective x) :
    word K l (fun i => r • Q.mulVec (x i) + b) =
      r ^ (-(Fintype.card ι : ℝ) * Δ) * word K l x :=
  (hk _ (l ∘ (Fintype.equivFin ι).symm) (x ∘ (Fintype.equivFin ι).symm)
    (hx.comp (Equiv.injective _))).1 Q b r hQ hr

omit [Fintype C] [Fintype S] [DecidableEq C] in
theorem ends_similar (Q : Frame 2) (r : ℝ) (b : Point 2) (v : C → Point 2) (w : C → ℝ)
    (x : C ⊕ S → Point 2) :
    ends (fun c => Q.mulVec (v c)) (fun c => r * w c) (fun k => r • Q.mulVec (x k) + b) =
      fun k => r • Q.mulVec (ends v w x k) + b := by
  funext k
  rcases k with ⟨c, s⟩ | s
  · simp only [ends, Sum.elim_inl, Matrix.mulVec_add, Matrix.mulVec_smul]
    module
  · rfl

theorem strength_scale (Δ B : ℝ) (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    strength Δ B (r * t) = r ^ (2 * Δ - 2) * strength Δ B t := by
  rw [← strength_mul Δ B hr ht, ← mul_assoc, ← Real.rpow_add hr, add_neg_cancel,
    Real.rpow_zero, one_mul]

theorem packed_similar (hk : Conformal K Δ) (hQ : Q.transpose * Q = 1) (hr : 0 < r)
    (b : Point 2) (B : ℝ) (v : C → Point 2) {w : C → ℝ} (hw : ∀ c, 0 < w c) (l : S → Fin 2)
    {x : C ⊕ S → Point 2} (hx : Injective (ends v w x)) :
    packed K Δ B (fun c => Q.mulVec (v c)) (fun c => r * w c) l
        (fun k => r • Q.mulVec (x k) + b) =
      ((∏ _c : C, r ^ (-2 : ℝ)) * ∏ _s : S, r ^ (-Δ)) * packed K Δ B v w l x := by
  have hc : (∏ _c : C, r ^ (2 * Δ - 2)) *
      r ^ (-(Fintype.card ((C × Bool) ⊕ S) : ℝ) * Δ) =
        (∏ _c : C, r ^ (-2 : ℝ)) * ∏ _s : S, r ^ (-Δ) := by
    simp only [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      ← Real.rpow_add hr, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    congr 1
    push_cast
    ring
  rw [← hc]
  simp only [packed, ends_similar, strength_scale Δ B hr (hw _), Finset.prod_mul_distrib,
    word_similar hk hQ hr b _ hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem value_similar (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (hQ : Q.transpose * Q = 1) (hr : 0 < r) (b : Point 2) (l : S → Fin 2) {v : C → Point 2}
    (hv : ∀ c, radius (v c) = 1) {x : C ⊕ S → Point 2} (hx : Injective x) :
    value K Δ B l (fun c => Q.mulVec (v c)) (fun k => r • Q.mulVec (x k) + b) =
      ((∏ _c : C, r ^ (-2 : ℝ)) * ∏ _s : S, r ^ (-Δ)) * value K Δ B l v x := by
  have := small_neBot (C := C)
  have hx' : Injective fun k => r • Q.mulVec (x k) + b := by
    intro i j hij
    have h₁ : Q.mulVec (x i) = Q.mulVec (x j) :=
      smul_right_injective (Point 2) hr.ne' (add_right_cancel hij)
    have h₂ := congrArg Q.transpose.mulVec h₁
    simp only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] at h₂
    exact hx h₂
  have hw : Tendsto (fun (w : C → ℝ) c => r * w c) (small C) (small C) := by
    refine tendsto_small fun c => tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero] using
        ((small_component c).mono_right nhdsWithin_le_nhds).const_mul r
    · exact ((small_component c).eventually self_mem_nhdsWithin).mono fun w hw => mul_pos hr hw
  have h₁ := packed_moving hν hS h ht B l
    (.of_forall fun _ c => (Stress.Geometry.radius_mulVec hQ (v c)).trans (hv c))
    (fun c => (Stress.Geometry.radius_mulVec hQ (v c)).trans (hv c))
    (tendsto_const_nhds (x := fun c => Q.mulVec (v c))) hw
    (tendsto_const_nhds (x := fun k => r • Q.mulVec (x k) + b)) hx'
  have h₂ := (value_tendsto hν hS h ht B l hv hx).const_mul
    ((∏ _c : C, r ^ (-2 : ℝ)) * ∏ _s : S, r ^ (-Δ))
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [ends_eventually hv hx, eventually_all.mpr fun c =>
    (small_component (C := C) c).eventually self_mem_nhdsWithin] with w hw hw'
  exact (packed_similar h.primary hQ hr b B v hw' l hw).symm

/-- Similarity covariance of the mixed kernel. -/
theorem kernel_similar (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : Fin n → Label) {x : Config 2 n} (hx : Injective x) (hQ : Q.transpose * Q = 1)
    (hr : 0 < r) (b : Point 2) :
    kernel K Δ B n (transform Q ∘ l) (fun i => r • Q.mulVec (x i) + b) =
      r ^ (-(∑ i, dimension (fun _ => Δ) (l i))) * kernel K Δ B n l x := by
  have hx' : Injective fun i => r • Q.mulVec (x i) + b := by
    intro i j hij
    have h₁ : Q.mulVec (x i) = Q.mulVec (x j) :=
      smul_right_injective (Point 2) hr.ne' (add_right_cancel hij)
    have h₂ := congrArg Q.transpose.mulVec h₁
    simp only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] at h₂
    exact hx h₂
  have hk := kernel_transport hν hS h ht B hx hx' (fun _ => Q) (fun _ => hQ)
    (fun _ => r ^ (-Δ)) (fun _ => r ^ (-2 : ℝ)) (fun C S _ _ _ e v t hv =>
      value_similar hν hS h ht B hQ hr b t hv (hx.comp e.injective)) l
  refine hk.trans (congrArg (· * kernel K Δ B n l x) ?_)
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hr]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases l i with v | u
  · rfl
  · simp [kind, dimension]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
