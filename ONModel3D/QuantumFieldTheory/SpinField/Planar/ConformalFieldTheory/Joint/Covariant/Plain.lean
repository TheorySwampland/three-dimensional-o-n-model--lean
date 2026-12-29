module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Label

/-!
# Covariance of words without currents

A word of spins in the real basis and stress tensors belongs to the
stress kernel, whose covariance is known. Linearity in each polarization
gives the same identity for arbitrary spin polarizations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Function Filter
open scoped Topology

open CurrentStressKernel (transform dimension)

variable {Δ Bj Bt : ℝ} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed}
    {τ : Point 2 → Point 2} {A : Point 2 → Frame 2} {r : Point 2 → ℝ} {D : Set (Point 2)} {n : ℕ}

/-- Covariance of one word at one configuration under a map τ with
orthogonal frames A and scale factors r. -/
def Holds (G : Mixed) (Δ : ℝ) (τ : Point 2 → Point 2) (A : Point 2 → Frame 2) (r : Point 2 → ℝ)
    (l : Fin n → Label) (x : Config 2 n) : Prop :=
  G n (fun i => transform (A (x i)) (l i)) (τ ∘ x) =
    (∏ i, r (x i) ^ (-dimension (fun _ => Δ) (l i))) * G n l x

/-- The same identity for all words of the stress kernel on a domain. -/
def StressHolds (Q : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (τ : Point 2 → Point 2)
    (A : Point 2 → Frame 2) (r : Point 2 → ℝ) (D : Set (Point 2)) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Frame 2) (x : Config 2 n), Injective x → (∀ i, x i ∈ D) →
    Q n (fun i => ScalarStressKernel.transform (A (x i)) (l i)) (τ ∘ x) =
      (∏ i, r (x i) ^ (-ScalarStressKernel.dimension (fun _ => Δ) (l i))) * Q n l x

/-- One for a current and zero for the other two species. -/
def weight : Label → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 0

/-- The number of currents in a word. -/
def number (l : Fin n → Label) : ℕ := ∑ i, weight (l i)

/-- Spins of the real basis and stress tensors as labels of the joint kernel. -/
def embed : Fin 2 ⊕ Frame 2 → Label := Sum.map (fun b => .inl (Pi.single b 1)) id

theorem holds_embed (hs : IsSplit Δ Bj Bt P Q G) (hQ : StressHolds Q Δ τ A r D)
    (l : Fin n → Fin 2 ⊕ Frame 2) {x : Config 2 n} (hx : Injective x) (hD : ∀ i, x i ∈ D)
    (hx' : Injective (τ ∘ x)) : Holds G Δ τ A r (embed ∘ l) x := by
  have h := hQ n l x hx hD
  rw [← hs.tensors n _ _ hx', ← hs.tensors n _ _ hx] at h
  have ht (i : Fin n) : transform (A (x i)) (embed (l i)) =
      embed (ScalarStressKernel.transform (A (x i)) (l i)) := by
    rcases l i with b | T <;> rfl
  have hd (i : Fin n) : dimension (fun _ => Δ) (embed (l i)) =
      ScalarStressKernel.dimension (fun _ => Δ) (l i) := by
    rcases l i with b | T <;> rfl
  simp only [Holds, comp_apply, ht, hd]
  exact h

/-- Covariance is linear in one polarization on which the frame acts
linearly. It follows from the coordinate polarizations. -/
theorem holds_linear {k : ℕ} {f : (Fin k → ℝ) → Label} {i : Fin n} {l : Fin n → Label}
    {x : Config 2 n} (T : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (hT : ∀ v, transform (A (x i)) (f v) = f (T v))
    (hd : ∀ v, dimension (fun _ => Δ) (f v) = dimension (fun _ => Δ) (f 0))
    (hG : ∀ l (y : Config 2 n), Injective y → IsLinearMap ℝ fun v => G n (update l i (f v)) y)
    (hx : Injective x) (hx' : Injective (τ ∘ x))
    (h : ∀ c, Holds G Δ τ A r (update l i (f (Pi.single c 1))) x) (v : Fin k → ℝ) :
    Holds G Δ τ A r (update l i (f v)) x := by
  have hl (v : Fin k → ℝ) : (fun j => transform (A (x j)) (update l i (f v) j)) =
      update (fun j => transform (A (x j)) (l j)) i (f (T v)) := by
    rw [← hT]
    exact funext fun j => apply_update (fun j => transform (A (x j))) l i (f v) j
  have hp (v : Fin k → ℝ) : ∏ j, r (x j) ^ (-dimension (fun _ => Δ) (update l i (f v) j)) =
      ∏ j, r (x j) ^ (-dimension (fun _ => Δ) (update l i (f 0) j)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_self, hd]
    · rw [update_of_ne hj, update_of_ne hj]
  simp only [Holds, hl, hp] at h ⊢
  have h₁ := hG (fun j => transform (A (x j)) (l j)) (τ ∘ x) hx'
  have h₂ := hG l x hx
  refine Current.Primary.linear_ext
    (f := fun v => G n (update (fun j => transform (A (x j)) (l j)) i (f (T v))) (τ ∘ x))
    (g := fun v => (∏ j, r (x j) ^ (-dimension (fun _ => Δ) (update l i (f 0) j))) *
      G n (update l i (f v)) x) ?_ ?_ h v
  · exact ⟨fun u v => by rw [map_add, h₁.map_add], fun c u => by rw [map_smul, h₁.map_smul]⟩
  · exact ⟨fun u v => by rw [h₂.map_add, mul_add],
      fun c u => by rw [h₂.map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩

/-- Covariance of every word without currents. -/
theorem holds_plain (hs : IsSplit Δ Bj Bt P Q G) (hQ : StressHolds Q Δ τ A r D)
    (l : Fin n → Label) (hl : number l = 0) {x : Config 2 n} (hx : Injective x)
    (hD : ∀ i, x i ∈ D) (hx' : Injective (τ ∘ x)) : Holds G Δ τ A r l x := by
  classical
  have key : ∀ s : Finset (Fin n), ∀ l : Fin n → Label, (∀ i, weight (l i) = 0) →
      (∀ i, i ∉ s → ∃ a, embed a = l i) → Holds G Δ τ A r l x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro l _ hl
      choose a ha using fun i => hl i (Finset.notMem_empty i)
      have he : l = embed ∘ a := funext fun i => (ha i).symm
      rw [he]
      exact holds_embed hs hQ a hx hD hx'
    | insert i s hi ih =>
      intro l hw hl
      rcases he : l i with (v | v) | T
      · rw [← update_eq_self i l, he]
        refine holds_linear (f := fun v : Fin 2 → ℝ => .inl (.inl v)) LinearMap.id
          (fun _ => rfl) (fun _ => rfl) (fun l y hy => hs.spinLinear n l y hy i) hx hx'
          (fun c => ih _ (fun j => ?_) fun j hj => ?_) v
        · rcases eq_or_ne j i with rfl | hji
          · rw [update_self]
            rfl
          · rw [update_of_ne hji]
            exact hw j
        · rcases eq_or_ne j i with rfl | hji
          · exact ⟨.inl c, by rw [update_self]; rfl⟩
          · rw [update_of_ne hji]
            exact hl j fun hm => (Finset.mem_insert.mp hm).elim hji hj
      · have h := hw i
        rw [he] at h
        exact absurd h one_ne_zero
      · refine ih l hw fun j hj => ?_
        rcases eq_or_ne j i with rfl | hji
        · exact ⟨.inr T, he.symm⟩
        · exact hl j fun hm => (Finset.mem_insert.mp hm).elim hji hj
  exact key Finset.univ l (fun i => (Finset.sum_eq_zero_iff.mp hl) i (Finset.mem_univ i))
    fun i hi => (hi (Finset.mem_univ i)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant
end
