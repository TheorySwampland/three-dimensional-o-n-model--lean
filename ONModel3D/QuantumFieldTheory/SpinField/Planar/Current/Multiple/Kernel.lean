module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Reindex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Definition

/-!
# The mixed kernel of currents and spins

Polarizations are expanded in the two colors and the three axes. For
currents along unit directions and spins of fixed color, the kernel is
the common limit of the magnetic pairs at the given directions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function Filter
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B : ℝ} {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] {n : ℕ}

/-- A color of a spin or an axis of a current. -/
abbrev Symbol : Type := Fin 2 ⊕ Fin 3

/-- Coordinates of a polarization. -/
def component : Label → Symbol → ℝ
  | .inl v, .inl a => v a
  | .inr p, .inr i => p.2 i
  | _, _ => 0

/-- Currents along the axes and spins of fixed color, in any order. -/
def basisKernel (K : Kernel 2) (Δ B : ℝ) (b : Fin n → Symbol) (x : Config 2 n) : ℝ :=
  value K Δ B (C := {i : Fin n // (b i).isRight = true}) (S := {i : Fin n // ¬ (b i).isRight = true})
    (fun s => Sum.elim id (fun _ => 0) (b s.val))
    (fun c => axis (Sum.elim (fun _ => 0) id (b c.val)))
    (x ∘ Equiv.sumCompl fun i => (b i).isRight = true)

/-- The mixed kernel. It is linear in every polarization. -/
def kernel (K : Kernel 2) (Δ B : ℝ) : Mixed := fun n l x =>
  ∑ b : Fin n → Symbol, (∏ i, component (l i) (b i)) * basisKernel K Δ B b x

theorem basis_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (e : C ⊕ S ≃ Fin n) (j : C → Fin 3) (t : S → Fin 2) {b : Fin n → Symbol}
    (hc : ∀ c, b (e (Sum.inl c)) = .inr (j c)) (hs : ∀ s, b (e (Sum.inr s)) = .inl (t s))
    {x : Config 2 n} (hx : Injective x) :
    basisKernel K Δ B b x = value K Δ B t (fun c => axis (j c)) (x ∘ e) := by
  let τ : C ≃ {i : Fin n // (b i).isRight = true} :=
    Equiv.ofBijective (fun c => ⟨e (Sum.inl c), by rw [hc]; rfl⟩) ⟨fun c d hcd =>
      Sum.inl_injective (e.injective (congrArg Subtype.val hcd)), fun i => by
        obtain ⟨k, hk⟩ := e.surjective i.val
        rcases k with c | s
        · exact ⟨c, Subtype.ext hk⟩
        · have hi := i.2
          rw [← hk, hs] at hi
          exact absurd hi (by simp)⟩
  let σ : S ≃ {i : Fin n // ¬ (b i).isRight = true} :=
    Equiv.ofBijective (fun s => ⟨e (Sum.inr s), by rw [hs]; simp⟩) ⟨fun c d hcd =>
      Sum.inr_injective (e.injective (congrArg Subtype.val hcd)), fun i => by
        obtain ⟨k, hk⟩ := e.surjective i.val
        rcases k with c | s
        · have hi := i.2
          rw [← hk, hc] at hi
          exact absurd rfl hi
        · exact ⟨s, Subtype.ext hk⟩⟩
  have hr := value_reindex hν hS h ht B τ σ (fun s => Sum.elim id (fun _ => 0) (b s.val))
    (v := fun c => axis (Sum.elim (fun _ => 0) id (b c.val))) (fun c => radius_axis _)
    (x := x ∘ Equiv.sumCompl fun i => (b i).isRight = true) (hx.comp (Equiv.injective _))
  rw [basisKernel, ← hr]
  congr 1
  · funext s
    change Sum.elim id (fun _ => 0) (b (e (Sum.inr s))) = _
    rw [hs]
    rfl
  · funext c
    change axis (Sum.elim (fun _ => 0) id (b (e (Sum.inl c)))) = _
    rw [hc]
    rfl
  · funext k
    rcases k with c | s <;> rfl

theorem component_spin (a : Fin 2) (b : Symbol) :
    component (spin a) b = if b = .inl a then 1 else 0 := by
  rcases b with b | i
  · simp [component, spin, Pi.single_apply]
  · simp [component, spin]

/-- Evaluation at unit directions and fixed colors. -/
theorem kernel_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (e : C ⊕ S ≃ Fin n) {u : C → Point 2} (hu : ∀ c, radius (u c) = 1) (t : S → Fin 2)
    {l : Fin n → Label} (hc : ∀ c, l (e (Sum.inl c)) = .inr ((), u c))
    (hs : ∀ s, l (e (Sum.inr s)) = spin (t s)) {x : Config 2 n} (hx : Injective x) :
    kernel K Δ B n l x = value K Δ B t u (x ∘ e) := by
  classical
  let f := fun (j : C → Fin 3) (i : Fin n) =>
    (Sum.elim (fun c => .inr (j c)) (fun s => .inl (t s)) (e.symm i) : Symbol)
  have hf₁ (j c) : f j (e (Sum.inl c)) = .inr (j c) := by simp [f]
  have hf₂ (j s) : f j (e (Sum.inr s)) = .inl (t s) := by simp [f]
  rw [value_expand hν hS h ht B t hu (hx.comp e.injective), kernel]
  symm
  refine Finset.sum_of_injOn f ?_ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
  · intro j _ k _ hjk
    funext c
    have := congrFun hjk (e (Sum.inl c))
    rw [hf₁, hf₁] at this
    exact Sum.inr_injective this
  · intro b _ hb
    have hz : ∃ i, component (l i) (b i) = 0 := by
      by_contra! hne
      have h₁ (c) : ∃ i, b (e (Sum.inl c)) = .inr i := by
        have := hne (e (Sum.inl c))
        rw [hc] at this
        rcases hbe : b (e (Sum.inl c)) with a | i
        · rw [hbe] at this
          exact absurd rfl this
        · exact ⟨i, rfl⟩
      have h₂ (s) : b (e (Sum.inr s)) = .inl (t s) := by
        have := hne (e (Sum.inr s))
        rw [hs, component_spin] at this
        by_contra hn
        exact this (ite_eq_right hn)
      choose j hj using h₁
      refine hb ⟨j, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      funext i
      obtain ⟨k, rfl⟩ := e.surjective i
      rcases k with c | s
      · rw [hf₁, hj]
      · rw [hf₂, h₂]
    obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
  · intro j _
    rw [basis_eq hν hS h ht B e j t (hf₁ j) (hf₂ j) hx, ← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    have hone : ∏ s, component (l (e (Sum.inr s))) (f j (e (Sum.inr s))) = 1 :=
      Finset.prod_eq_one fun s _ => by rw [hs, hf₂, component_spin, ite_eq_left rfl]
    rw [hone, mul_one]
    exact Finset.prod_congr rfl fun c _ => by rw [hc, hf₁]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
