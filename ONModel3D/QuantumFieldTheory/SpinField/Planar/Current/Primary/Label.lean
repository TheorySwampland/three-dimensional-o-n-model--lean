module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Kernel

/-!
# Reduction to spin components and unit currents

A function of the labels which is linear in every polarization is
determined by two spin components and the coordinate currents. Words of
such labels are listed by their currents and their spins.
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
    {f g : (Fin n → Label) → ℝ}

/-- Linearity in the polarization of each slot, with the type fixed. -/
structure Multi (f : (Fin n → Label) → ℝ) : Prop where
  spin_linear : ∀ l i, IsLinearMap ℝ fun v : SpinVector => f (update l i (.inl v))
  vector_linear : ∀ l i, IsLinearMap ℝ fun u : Point 2 => f (update l i (.inr ((), u)))

/-- A spin component or a coordinate current. -/
def Basic (l : Label) : Prop := (∃ c : Fin 2, l = spin c) ∨ ∃ i : Fin 3, l = vector i

/-- A spin component or a current along a unit vector. -/
def Unital (l : Label) : Prop :=
  (∃ c : Fin 2, l = spin c) ∨ ∃ u : Point 2, radius u = 1 ∧ l = .inr ((), u)

theorem radius_axis (i : Fin 3) : radius (axis i : Point 2) = 1 := by
  fin_cases i <;> simp [radius, axis, Fin.sum_univ_three]

theorem Basic.unital {l : Label} (h : Basic l) : Unital l :=
  h.imp_right fun ⟨i, hi⟩ => ⟨axis i, radius_axis i, hi⟩

theorem linear_ext {k : ℕ} {f g : (Fin k → ℝ) → ℝ} (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g)
    (h : ∀ c, f (Pi.single c 1) = g (Pi.single c 1)) (v : Fin k → ℝ) : f v = g v := by
  have he : hf.mk' f = hg.mk' g :=
    LinearMap.pi_ext' fun c => LinearMap.ext_ring (h c)
  exact congrArg (fun T : (Fin k → ℝ) →ₗ[ℝ] ℝ => T v) he

/-- Equality on basic labels gives equality for all polarizations. -/
theorem Multi.ext (hf : Multi f) (hg : Multi g) (h : ∀ l, (∀ j, Basic (l j)) → f l = g l)
    (l : Fin n → Label) : f l = g l := by
  classical
  have key : ∀ s : Finset (Fin n), ∀ l : Fin n → Label, (∀ j, j ∉ s → Basic (l j)) →
      f l = g l := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun l hl => h l fun j => hl j (Finset.notMem_empty j)
    | insert i s hi ih =>
      intro l hl
      have hb (w : Label) (hw : Basic w) : f (update l i w) = g (update l i w) := by
        refine ih _ fun j hj => ?_
        rcases eq_or_ne j i with rfl | hji
        · rwa [update_self]
        · rw [update_of_ne hji]
          exact hl j fun hm => (Finset.mem_insert.mp hm).elim hji hj
      rw [← update_eq_self i l]
      rcases l i with v | ⟨u, w⟩
      · exact linear_ext (hf.spin_linear l i) (hg.spin_linear l i) (fun c => hb (spin c) (.inl ⟨c, rfl⟩)) v
      · exact linear_ext (hf.vector_linear l i) (hg.vector_linear l i)
          (fun c => hb (vector c) (.inr ⟨c, rfl⟩)) w
  exact key Finset.univ l fun j hj => (hj (Finset.mem_univ j)).elim

theorem component_spin_linear (b : Symbol) :
    IsLinearMap ℝ fun v : SpinVector => component (.inl v) b := by
  rcases b with a | i
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨fun _ _ => (add_zero _).symm, fun c _ => (smul_zero c).symm⟩

theorem component_vector_linear (b : Symbol) :
    IsLinearMap ℝ fun u : Point 2 => component (.inr ((), u)) b := by
  rcases b with a | i
  · exact ⟨fun _ _ => (add_zero _).symm, fun c _ => (smul_zero c).symm⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem sum_linear {k : ℕ} {F : (Fin n → Symbol) → ℝ} {w : (Fin k → ℝ) → Label}
    (hw : ∀ b, IsLinearMap ℝ fun v => component (w v) b) (l : Fin n → Label) (i : Fin n) :
    IsLinearMap ℝ fun v => ∑ b : Fin n → Symbol,
      (∏ j, component (update l i (w v) j) (b j)) * F b := by
  have he (v : Fin k → ℝ) (b : Fin n → Symbol) : ∏ j, component (update l i (w v) j) (b j) =
      component (w v) (b i) * ∏ j ∈ Finset.univ.erase i, component (l j) (b j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
  constructor
  · intro v u
    simp only [he, (hw _).map_add, add_mul, Finset.sum_add_distrib]
  · intro c v
    simp only [he, (hw _).map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Any sum over symbols is linear in every polarization. -/
theorem multi_sum (F : (Fin n → Symbol) → ℝ) :
    Multi fun l => ∑ b : Fin n → Symbol, (∏ j, component (l j) (b j)) * F b :=
  ⟨fun l i => sum_linear component_spin_linear l i,
    fun l i => sum_linear (k := 3) component_vector_linear l i⟩

theorem kernel_multi (K : Kernel 2) (Δ B : ℝ) (x : Config 2 n) :
    Multi fun l => kernel K Δ B n l x := multi_sum fun b => basisKernel K Δ B b x

/-- The slots of a word, with the currents first. -/
abbrev Vectors (l : Fin n → Label) : Type := {i : Fin n // (l i).isRight = true}

/-- The spin slots of a word. -/
abbrev Spins (l : Fin n → Label) : Type := {i : Fin n // ¬ (l i).isRight = true}

/-- The listing of all slots. -/
def listing (l : Fin n → Label) : Vectors l ⊕ Spins l ≃ Fin n :=
  Equiv.sumCompl fun i => (l i).isRight = true

theorem exists_listing {l : Fin n → Label} (hl : ∀ j, Unital (l j)) :
    ∃ (u : Vectors l → Point 2) (t : Spins l → Fin 2), (∀ c, radius (u c) = 1) ∧
      (∀ c, l (listing l (.inl c)) = .inr ((), u c)) ∧
      ∀ s, l (listing l (.inr s)) = spin (t s) := by
  have hu (c : Vectors l) : ∃ u : Point 2, radius u = 1 ∧ l c.val = .inr ((), u) := by
    rcases hl c.val with ⟨a, ha⟩ | hu
    · have hc := c.2
      rw [ha] at hc
      exact absurd hc (by simp [spin])
    · exact hu
  have ht (s : Spins l) : ∃ a : Fin 2, l s.val = spin a := by
    rcases hl s.val with ha | ⟨u, _, hu⟩
    · exact ha
    · exact absurd (by rw [hu]; rfl) s.2
  choose u h₁ h₂ using hu
  choose t h₃ using ht
  exact ⟨u, t, h₁, h₂, h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
