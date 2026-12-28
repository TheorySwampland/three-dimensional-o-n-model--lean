module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology ContDiff

/-! The single-insertion functional is determined on compact test windows by
the integral of the finite-width pair, also when magnetic supports overlap. -/

variable (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) {n : ℕ}

/-- Density with one split stress and a word of vector-valued spin tests. -/
def splitDensity (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (h : ℝ) :
    Point 2 × Config 2 n → ℝ :=
  spinTestDensity f fun x l y => splitStress G Δ B h (A x) x (.inl ∘ l) y

/-- Take the limit only after integrating the whole word. Its values outside
the test class are immaterial. -/
def splitInsertion : Insertion :=
  fun _ f A => limUnder (𝓝[>] (0 : ℝ)) fun h => ∫ p, splitDensity G Δ B f A h p

/-- The contact estimate needed for arbitrary, possibly overlapping tests. -/
def HasInsertionLimit : Prop :=
  ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ A : Point 2 → Tensor, IsWindow A →
      (∀ᶠ h in 𝓝[>] 0, Integrable (splitDensity G Δ B f A h)) ∧
      ∃ t : ℝ, Tendsto (fun h => ∫ p, splitDensity G Δ B f A h p) (𝓝[>] 0) (𝓝 t)

theorem splitDensity_add (f : Fin n → SpinTest 2) (A D : Point 2 → Tensor) (h : ℝ)
    (p : Point 2 × Config 2 n) :
    splitDensity G Δ B f (A + D) h p =
      splitDensity G Δ B f A h p + splitDensity G Δ B f D h p := by
  simp only [splitDensity, spinTestDensity, Pi.add_apply, splitStress_add, add_mul,
    Finset.sum_add_distrib]

theorem splitDensity_smul (f : Fin n → SpinTest 2) (c : ℝ) (A : Point 2 → Tensor) (h : ℝ)
    (p : Point 2 × Config 2 n) :
    splitDensity G Δ B f (c • A) h p = c * splitDensity G Δ B f A h p := by
  simp only [splitDensity, spinTestDensity, Pi.smul_apply, splitStress_smul, mul_assoc,
    Finset.mul_sum]

/-- Each term already discards a pure trace, with no assumption on the kernel. -/
theorem splitInsertion_traceless (f : Fin n → SpinTest 2) (g : Point 2 → ℝ) :
    splitInsertion G Δ B n f (fun x => g x • (1 : Tensor)) = 0 := by
  refine Tendsto.limUnder_eq ?_
  simp [splitDensity, spinTestDensity, splitStress_smul]

variable {G Δ B} {T U : Insertion} {f : Fin n → SpinTest 2} {A D : Point 2 → Tensor}

theorem HasInsertionLimit.limit (h : HasInsertionLimit G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    (∀ᶠ r in 𝓝[>] 0, Integrable (splitDensity G Δ B f A r)) ∧
    Tendsto (fun r => ∫ p, splitDensity G Δ B f A r p) (𝓝[>] 0)
      (𝓝 (splitInsertion G Δ B n f A)) := by
  obtain ⟨hi, t, ht⟩ := h n f hf A hA
  refine ⟨hi, ?_⟩
  rw [splitInsertion, ht.limUnder_eq]
  exact ht

theorem IsStressInsertion.hasInsertionLimit (h : IsStressInsertion G Δ B T) :
    HasInsertionLimit G Δ B := by
  intro m u hu E hE
  exact ⟨(h.limit m u hu E hE).1, T m u E, (h.limit m u hu E hE).2⟩

theorem IsStressInsertion.eq_splitInsertion (h : IsStressInsertion G Δ B T)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    T n f A = splitInsertion G Δ B n f A :=
  (h.limit n f hf A hA).2.limUnder_eq.symm

/-- Uniqueness is asserted on exactly the compact test class. -/
theorem IsStressInsertion.unique (h : IsStressInsertion G Δ B T)
    (h' : IsStressInsertion G Δ B U) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hA : IsWindow A) : T n f A = U n f A :=
  tendsto_nhds_unique (h.limit n f hf A hA).2 (h'.limit n f hf A hA).2

theorem HasInsertionLimit.add (h : HasInsertionLimit G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hD : IsWindow D) :
    splitInsertion G Δ B n f (A + D) =
      splitInsertion G Δ B n f A + splitInsertion G Δ B n f D := by
  obtain ⟨hi, ht⟩ := h.limit hf hA
  obtain ⟨hi', ht'⟩ := h.limit hf hD
  refine Tendsto.limUnder_eq ((ht.add ht').congr' ?_)
  filter_upwards [hi, hi'] with r hr hr'
  simp only [splitDensity_add, integral_add hr hr']

theorem HasInsertionLimit.smul (h : HasInsertionLimit G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (c : ℝ) (hA : IsWindow A) :
    splitInsertion G Δ B n f (c • A) = c * splitInsertion G Δ B n f A := by
  refine Tendsto.limUnder_eq (((h.limit hf hA).2.const_mul c).congr' ?_)
  exact Eventually.of_forall fun r => by simp only [splitDensity_smul, integral_const_mul]

theorem IsStressInsertion.add (h : IsStressInsertion G Δ B T)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hD : IsWindow D) :
    T n f (A + D) = T n f A + T n f D := by
  rw [h.eq_splitInsertion hf (hA.add hD), h.eq_splitInsertion hf hA, h.eq_splitInsertion hf hD]
  exact h.hasInsertionLimit.add hf hA hD

theorem IsStressInsertion.smul (h : IsStressInsertion G Δ B T)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (c : ℝ) (hA : IsWindow A) :
    T n f (c • A) = c * T n f A := by
  rw [h.eq_splitInsertion hf (hA.smul c), h.eq_splitInsertion hf hA]
  exact h.hasInsertionLimit.smul hf c hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
