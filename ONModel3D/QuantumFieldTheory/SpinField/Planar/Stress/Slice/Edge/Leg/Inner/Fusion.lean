module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Kernel

/-! # The fused value is independent of the face orientation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d R : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

/-- The root, spectator positions and magnetic labels stay fixed while
the two moving points undergo the same orthogonal transformation. -/
theorem frozen_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (k : Fin (n+1)) (l : Fin (n+1) → Fin 2) {y : Config 2 (n+1)} (hy : Function.Injective y) :
    ∃ L : ℝ, ∀ Q : Tensor, Q.transpose * Q = 1 →
      Tendsto (fun t : Spacing => t.val ^ (2*Δ) * ∑ i : Fin 2,
        K (n+3) (Fin.cons i (Fin.cons i l))
          (Fin.cons (place Q (y k) (t.val • u)) (Fin.cons (place Q (y k) (t.val • v)) y)))
        atBot (𝓝 L) := by
  obtain ⟨c, hc⟩ := Fusion.magnetic_of_conformal hν hS h (l k) u v hu hv huv
  refine ⟨c * K _ l y, fun Q hQ => ?_⟩
  let e := Equiv.swap 0 k
  let x := localPoint Q (y k) ∘ (y ∘ e)
  have hx : Function.Injective x := local_injective hQ e _ hy
  have he : e 0 = k := Equiv.swap_apply_left _ _
  have hl : Fin.cons (l k) (Fin.tail (l ∘ e)) = l ∘ e := by
    simpa only [Function.comp_apply, he] using Fin.cons_self_tail (l ∘ e)
  have hx₀ : x 0 = 0 := by simp [x, he, localPoint]
  have hx' : (Fin.cons 0 (Fin.tail x) : Config 2 (n+1)) = x := by
    simpa only [hx₀] using Fin.cons_self_tail x
  have hi : Function.Injective (Fin.cons 0 (Fin.tail x)) := by rw [hx']; exact hx
  have ht := (hc n (Fin.tail (l ∘ e)) (Fin.tail x) hi).comp spacing_right
  have hu' := spacing_right.eventually (Fusion.Cartesian.eventually_injective hi hu hv huv)
  erw [hl, hx'] at ht
  simp only [hx'] at hu'
  have hm : K _ (l ∘ e) x = K _ l y := transport hν hS h hQ e _ l hx
  erw [hm] at ht
  refine ht.congr' ?_
  filter_upwards [hu'] with t hI
  exact congrArg (t.val ^ (2*Δ) * ·) (Finset.sum_congr rfl fun i _ =>
    (transport_pair hν hS h hQ e (y k) l i hI).symm)

theorem face_pair (k : Fin n) (t : Spacing) (j : Fin 3) (s : Bool) (q : Space n) :
    Insertion.pairConfig ((Real.sqrt 2 * t.val) • faceDirection j s)
      (chart k t j s q 0, Fin.tail (chart k t j s q)) =
        Fin.cons (place (frame j s) (q.1 k) (t.val • (q.2 + base)))
          (Fin.cons (place (frame j s) (q.1 k) (t.val • (q.2 - base))) q.1) := by
  simp only [Insertion.pairConfig, chart, Fin.cons_zero, Fin.tail_cons, place,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, frame_base,
    smul_add, smul_sub, smul_smul, mul_comm t.val (Real.sqrt 2)]
  congr 1
  · abel
  · congr 1
    abel

theorem spin_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (k : Fin n) (l : Fin n → Fin 2) (q : Space n)
    (hy : Function.Injective q.1) (hu : q.2 + base ≠ 0) (hv : q.2 - base ≠ 0) :
    ∃ L : ℝ, ∀ j : Fin 3, ∀ s : Bool, Tendsto (fun t : Spacing =>
      t.val ^ (2*Δ) * ∑ i : Fin 2, K (n+2) (Fin.cons i (Fin.cons i l))
        (Insertion.pairConfig ((Real.sqrt 2 * t.val) • faceDirection j s)
          (chart k t j s q 0, Fin.tail (chart k t j s q)))) atBot (𝓝 L) := by
  have huv : q.2 + base ≠ q.2 - base := by
    rw [sub_eq_add_neg]
    exact fun h => base_ne (neg_eq_self.mp (add_left_cancel h).symm)
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    obtain ⟨L, hl⟩ := frozen_limit hν hS h hu hv huv k l hy
    refine ⟨L, fun j s => ?_⟩
    simp only [face_pair]
    exact hl _ (frame_orthogonal j s)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
