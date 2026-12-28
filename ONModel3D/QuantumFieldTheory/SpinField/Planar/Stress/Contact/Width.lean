module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Width

/-!
# Widths for a single smeared stress tensor

It suffices to treat one basic schedule at a time. The diagonal and
off-diagonal windows select their own parts of the reading. A common
subsequence replaces any unbounded calibrated schedule by a growing
schedule or a fixed one, with the ratio tending to one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- Contact convergence for a shared schedule, with fixed reference,
growing width or constant calibrated width. -/
def BasicContact (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (T : Insertion) : Prop :=
  ∀ a : ℕ → Spacing, Vanishing a → ∀ w : Width, Fits D a w → BasicWidth w →
    ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
      ∀ A : Point 2 → Tensor, IsWindow A →
        Tendsto (fun k => smeared ν S Δ B z D (a k) k (fun _ => w) f A) atTop (𝓝 (T n f A))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration}
    {T : Insertion} {a : ℕ → Spacing} {n : ℕ} {f : Fin n → SpinTest 2}
    {A : Point 2 → Tensor}

/-- For a projected test only the schedule of the chosen part occurs. -/
theorem smeared_component_width (b : Spacing) (k : ℕ) (W : Part → Width) (c : Part) :
    smeared ν S Δ B z D b k W f (fun y => component (A y) c) =
    smeared ν S Δ B z D b k (fun _ => W c) f (fun y => component (A y) c) := by
  simp only [smeared, readTensor_component]

/-- The calibrated-width asymptotic and convergence for the basic schedules
suffice for independent, possibly oscillating, schedules in the two parts. -/
theorem contact_of_basic (hS : IsRawField S) (hD : Calibrated ν Δ B z D)
    (h : BasicContact ν S Δ B z D T) (ha : Vanishing a) :
    Contact ν S Δ B z D T a := by
  intro W hW n f hf A hA
  have hsplit := contact_split_of_reference hS hf hA
    (h a ha .reference trivial trivial n f hf)
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ, hψ, V, r, hv, hb, hr, he⟩ :=
    exists_width_subseq hD (fun _ : Unit => W) (fun _ => hW) hφ
  refine ⟨ψ, ?_⟩
  have hav : Vanishing (a ∘ φ ∘ ψ) := ha.comp (hφ.comp hψ.tendsto_atTop)
  have hpart (c : Part) := (hr () c).mul
    (h _ hav (V () c) (hv () c) (hb () c) n f hf _ (isWindow_component hA c))
  have ht := (hpart .diagonal).add (hpart .shear)
  rw [one_mul, one_mul, ← hsplit] at ht
  refine ht.congr fun k => ?_
  rw [← smeared_component_width _ k (V ()) .diagonal,
    ← smeared_component_width _ k (V ()) .shear]
  symm
  refine smeared_combination hS hf (isWindow_component hA .diagonal).1
    (isWindow_component hA .shear).1 fun y => ?_
  rw [readTensor_component, readTensor_component, readTensor, he () .diagonal, he () .shear]

/-- No further convergence hypothesis is needed for general width schedules. -/
theorem basicContact_iff (hS : IsRawField S) (hD : Calibrated ν Δ B z D) :
    BasicContact ν S Δ B z D T ↔
      ∀ a, Vanishing a → Contact ν S Δ B z D T a :=
  ⟨fun h _ ha => contact_of_basic hS hD h ha,
    fun h a ha w hw _ => h a ha (fun _ => w) (fun _ => hw)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
