module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Masked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Transport

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology ContDiff

/-! The contact insertion is fixed by the magnetic kernel on the compact test
class. Values assigned to a point kernel at coincidences do not enter either
the contact integral or its deleted part. -/

variable {G H : ScalarStressKernel 2 (Fin 2)} {μ μ' : FieldLaw 2} {K : Kernel 2}
  {Δ B B' : ℝ} {T T' : Insertion} {n : ℕ}

/-- A separated magnetic word with an additional antipodal pair, summed over
the two matching colors and the six faces. -/
def magneticSplitDensity (K : Kernel 2) (Δ B : ℝ) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (h : ℝ) : Point 2 × Config 2 n → ℝ :=
  spinTestDensity f fun x l y =>
    (-(3 * Δ) / (8 * Real.pi * B)) * ((2 * h) ^ (2 * Δ - 3) / 2) *
      ∑ k : Fin 3, ∑ s : Bool, weight (A x) k s *
        ∑ i : Fin 2, K (n+2) (Fin.cons i (Fin.cons i l))
          (Insertion.pairConfig (h • faceDirection k s) (x, y))

theorem splitDensity_ae_magnetic
    (hG : ∀ m (a : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ a) x = K m a x)
    (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) {h : ℝ} (hh : 0 < h) :
    splitDensity G Δ B f A h =ᵐ[volume] magneticSplitDensity K Δ B f A h := by
  have hi : ∀ᵐ p : Point 2 × Config 2 n, ∀ k s,
      Function.Injective (Insertion.pairConfig (h • faceDirection k s) p) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun s =>
      Insertion.ae_pairConfig (smul_ne_zero hh.ne' (faceDirection_ne_zero k s)) n
  filter_upwards [hi] with p hp
  unfold splitDensity magneticSplitDensity spinTestDensity splitStress
  refine Finset.sum_congr rfl fun l _ => ?_
  refine congrArg₂ (· * · : ℝ → ℝ → ℝ) (congrArg₂ (· * · : ℝ → ℝ → ℝ) rfl ?_) rfl
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  refine congrArg₂ (· * · : ℝ → ℝ → ℝ) rfl ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := hG (n+2) (Fin.cons i (Fin.cons i l)) _ (hp k s)
  rw [Fin.comp_cons, Fin.comp_cons] at he
  exact he

/-- A canonical representative built solely out of the given magnetic data. -/
def magneticInsertion (K : Kernel 2) (Δ B : ℝ) : Insertion :=
  fun _ f A => limUnder (𝓝[>] (0 : ℝ)) fun h => ∫ p, magneticSplitDensity K Δ B f A h p

theorem splitInsertion_eq_magnetic
    (hG : ∀ m (a : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ a) x = K m a x) :
    splitInsertion G Δ B = magneticInsertion K Δ B := by
  funext m f A
  unfold splitInsertion magneticInsertion limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact integral_congr_ae (splitDensity_ae_magnetic hG f A hh)

/-- The single insertion for any realization on this kernel is determined
on all compact tensor and spin windows, including overlapping windows. -/
theorem IsConformalStressTensor.insertion_unique
    (h : IsConformalStressTensor μ K Δ B G T)
    (h' : IsConformalStressTensor μ' K Δ B' H T') (f : Fin n → SpinTest 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (A : Point 2 → Tensor) (hA : IsWindow A) :
    T n f A = T' n f A := by
  rw [h.insertion.eq_splitInsertion hf hA, h'.insertion.eq_splitInsertion hf hA,
    splitInsertion_eq_magnetic h.magnetization, splitInsertion_eq_magnetic h'.magnetization,
    tendsto_nhds_unique h.shear h'.shear]

/-- A common magnetic kernel and dimension determine the shear parameter,
all distinct-point mixed correlations, and the full compact contact class. -/
theorem IsConformalStressTensor.unique_data
    (h : IsConformalStressTensor μ K Δ B G T)
    (h' : IsConformalStressTensor μ' K Δ B' H T') :
    B = B' ∧
    (∀ m (l : Fin m → Fin 2 ⊕ Tensor) (x : Config 2 m), Function.Injective x →
      G m l x = H m l x) ∧
    ∀ m (f : Fin m → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
      ∀ A : Point 2 → Tensor, IsWindow A → T m f A = T' m f A :=
  ⟨tendsto_nhds_unique h.shear h'.shear, h.kernel_unique h',
    fun _ f hf A hA => h.insertion_unique h' f hf A hA⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
