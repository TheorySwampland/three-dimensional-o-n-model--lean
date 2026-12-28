module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Positivity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry

/-!
# From pair splitting and the Ward charge to the continuum normalization

The coefficient is read from the given scalar fourth moment. Its sign,
its agreement with the splitting parameter, and the two-stress formula
are all consequences of the same mixed kernel.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

/-- The fourth-moment and stress two-point tests follow from splitting
against magnetic and stress spectators, respectively. -/
theorem tensor_of_splitting (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : G.IsConformal (fun _ => Δ))
    (hs : HasPointSplitting G Δ B) (hi : IsStressInsertion G Δ B T)
    (hw : Ward μ Δ T) : IsConformalStressTensor μ K Δ B G T := by
  have ht := threePoint_of_ward hc hi hw h.normalized
  have hd : 0 < Δ := one_half_pos.trans h.lower
  exact {
    positive := positive_of_splitting hd hc hs ht
    shear := shear_of_splitting hd h.primary hm hs ht
    magnetization := hm
    conformal := hc
    twoPoint := fun y hy A D hA ha _ hd' => twoPoint_of_splitting hc ht hs y hy A D hA ha hd'
    threePoint := ht
    splitting := hs
    insertion := hi
    ward := hw
  }

/-- The charge can be tested on the finite-width integrals. -/
theorem HasInsertionLimit.ward_iff (hi : HasInsertionLimit G Δ B) :
    Ward μ Δ (splitInsertion G Δ B) ↔
      ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
        ∀ v : Fin 3 → RealTest, (∀ i, HasCompactSupport ⇑(v i)) →
          Tendsto (fun r => ∫ p, splitDensity G Δ B f (strain v) r p)
            (𝓝[>] 0) (𝓝 (wardResponse μ Δ v f)) := by
  rw [ward_iff_response]
  constructor
  · intro hw n f hf v hv
    rw [← hw n f hf v hv]
    exact (hi.limit hf (strain_isWindow hv)).2
  · intro hw n f hf v hv
    exact tendsto_nhds_unique (hi.limit hf (strain_isWindow hv)).2 (hw n f hf v hv)

/-- Construct the representative on compact test windows using a signed
cutoff estimate and a Ward identity with separated magnetic windows. -/
theorem tensor_of_split_tail (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : G.IsConformal (fun _ => Δ))
    (hs : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B)
    (he : HasSplitTail G Δ B) (hw : WardSeparated μ Δ (splitInsertion G Δ B))
    (hsmall : WardSmallInsertion Δ (splitInsertion G Δ B)) :
    IsConformalStressTensor μ K Δ B G (splitInsertion G Δ B) := by
  have hi := he.insertion h.moments h.primary hm hs hb
  exact tensor_of_splitting h hm hc hs hi (ward_of_contact_bound h hi hw hsmall)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
