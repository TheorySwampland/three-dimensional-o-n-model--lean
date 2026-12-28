module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Internal

/-! The stress–spin–spin Ward coefficient is equivalent to the nonzero
radial shear normalization for a conformal split extension of the given
magnetic scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry
open scoped Topology

open QFTInfra.Field.CorrelationFunction MeasureTheory NonGaussian Scaling

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)}

/-- Spin symmetry and the fourth moment of the same field supply the
scalar pair trace. Only the four-spin sector of the mixed kernel is used. -/
theorem threePoint_of_shear (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = K 4 l x)
    (hs : HasPointSplitting G Δ B) (hB : B ≠ 0)
    (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B)) : HasStressThreePoint G Δ := by
  apply threePoint_of_shear_four hc _ _ hm hs hB hl
  · intro l x hx
    refine ⟨?_, (h.primary 4 l x hx).2⟩
    simpa only [Nat.cast_ofNat] using (h.primary 4 l x hx).1
  · exact fun i j _ hx => Shear.kernel_pair_trace h.internal h.reconstruction.1 h.separated i j hx

theorem threePoint_iff_shear (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hs : HasPointSplitting G Δ B) :
    HasStressThreePoint G Δ ↔
      B ≠ 0 ∧ Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B) := by
  have hd := (show (0 : ℝ) < 1 / 2 by norm_num).trans h.lower
  exact ⟨fun ht => ⟨nonzero_of_splitting hd hs ht, shear_of_splitting hd h.primary hm hs ht⟩,
    fun hb => threePoint_of_shear h hc (hm 4) hs hb.1 hb.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
