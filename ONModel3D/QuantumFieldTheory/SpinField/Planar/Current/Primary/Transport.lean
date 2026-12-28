module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Label

/-!
# Passing from unit currents to all polarizations

A motion of space turns each current polarization by an orthogonal
matrix at its own point. Both sides of a covariance identity are linear
in the polarizations. It is therefore enough to compare the limits of
magnetic pairs along unit directions.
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

open ScalarCurrentKernel (transform dimension)

/-- A factor which only depends on the type of a slot. -/
def kind (α β : ℝ) : Label → ℝ
  | .inl _ => α
  | .inr _ => β

theorem turn_update (A : Fin n → Frame 2) (l : Fin n → Label) (i : Fin n) (w : Label) :
    (fun j => transform (A j) (update l i w j)) =
      update (fun j => transform (A j) (l j)) i (transform (A i) w) :=
  funext fun j => apply_update (fun j => transform (A j)) l i w j

theorem Multi.turn {f : (Fin n → Label) → ℝ} (hf : Multi f) (A : Fin n → Frame 2) :
    Multi fun l => f fun j => transform (A j) (l j) := by
  constructor
  · intro l i
    simp only [turn_update]
    exact hf.spin_linear _ i
  · intro l i
    simp only [turn_update]
    have h := hf.vector_linear (fun j => transform (A j) (l j)) i
    exact ⟨fun u v => by
        simpa only [transform, Matrix.mulVec_add] using h.map_add ((A i).mulVec u) ((A i).mulVec v),
      fun c u => by
        simpa only [transform, Matrix.mulVec_smul] using h.map_smul c ((A i).mulVec u)⟩

theorem Multi.weighted {f : (Fin n → Label) → ℝ} (hf : Multi f) (α β : Fin n → ℝ) :
    Multi fun l => (∏ j, kind (α j) (β j) (l j)) * f l := by
  have he (l : Fin n → Label) (i : Fin n) (w : Label) :
      ∏ j, kind (α j) (β j) (update l i w j) =
        kind (α i) (β i) w * ∏ j ∈ Finset.univ.erase i, kind (α j) (β j) (l j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
  constructor
  · intro l i
    have h := hf.spin_linear l i
    have hs (v : SpinVector) : ∏ j, kind (α j) (β j) (update l i (.inl v) j) =
        α i * ∏ j ∈ Finset.univ.erase i, kind (α j) (β j) (l j) := he l i _
    simp only [hs]
    exact ⟨fun u v => by rw [h.map_add, mul_add],
      fun c u => by rw [h.map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩
  · intro l i
    have h := hf.vector_linear l i
    have hs (u : Point 2) : ∏ j, kind (α j) (β j) (update l i (.inr ((), u)) j) =
        β i * ∏ j ∈ Finset.univ.erase i, kind (α j) (β j) (l j) := he l i _
    simp only [hs]
    exact ⟨fun u v => by rw [h.map_add, mul_add],
      fun c u => by rw [h.map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩

/-- A covariance identity for all words follows from the one for pairs. -/
theorem kernel_transport (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    {x x' : Config 2 n} (hx : Injective x) (hx' : Injective x') (A : Fin n → Frame 2)
    (hA : ∀ i, (A i).transpose * A i = 1) (α β : Fin n → ℝ)
    (hv : ∀ (C S : Type) [Fintype C] [Fintype S] [DecidableEq C] (e : C ⊕ S ≃ Fin n)
      (v : C → Point 2) (t : S → Fin 2), (∀ c, radius (v c) = 1) →
        value K Δ B t (fun c => (A (e (.inl c))).mulVec (v c)) (x' ∘ e) =
          ((∏ c, β (e (.inl c))) * ∏ s, α (e (.inr s))) * value K Δ B t v (x ∘ e))
    (l : Fin n → Label) :
    kernel K Δ B n (fun i => transform (A i) (l i)) x' =
      (∏ i, kind (α i) (β i) (l i)) * kernel K Δ B n l x := by
  classical
  refine Multi.ext ((kernel_multi K Δ B x').turn A) ((kernel_multi K Δ B x).weighted α β)
    (fun l hl => ?_) l
  obtain ⟨u, t, hu, hc, hs⟩ := exists_listing fun j => (hl j).unital
  have hp : ∏ i, kind (α i) (β i) (l i) =
      (∏ c, β (listing l (.inl c))) * ∏ s, α (listing l (.inr s)) := by
    rw [← (listing l).prod_comp, Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun c _ => by rw [hc]; rfl
    · exact Finset.prod_congr rfl fun s _ => by rw [hs]; rfl
  rw [kernel_eq hν hS h ht B (listing l) hu t hc hs hx, hp,
    kernel_eq hν hS h ht B (listing l)
      (u := fun c => (A (listing l (.inl c))).mulVec (u c))
      (fun c => (Stress.Geometry.radius_mulVec (hA _) (u c)).trans (hu c)) t
      (fun c => by rw [hc]; rfl) (fun s => by rw [hs]; rfl) hx']
  exact hv _ _ (listing l) u t hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
