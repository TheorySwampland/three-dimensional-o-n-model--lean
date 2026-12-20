module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Split
public import ONModel3D.StatisticalMechanics.Prism.Ends
public import ONModel3D.StatisticalMechanics.Prism.Restriction

/-! Integer layer locations of the half-step samples in
ising-ii/prism/sampling.md, lines 18–30. The bottom of the free cube
has height -L, so edge i starts at height i-L. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open MeasureTheory LayerChain

variable {N : ℕ+} {S B : Finset Site} {β : ℝ}

def liftTest (h : S ⊆ B) (D : C(Pattern N S × Pattern N S, ℝ)) :
    C(Pattern N B × Pattern N B, ℝ) :=
  ⟨fun p => D (cut h p.1, cut h p.2), D.continuous.comp
    (((cut h).continuous.comp continuous_fst).prodMk ((cut h).continuous.comp continuous_snd))⟩

theorem liftTest_apply (h : S ⊆ B) (D : C(Pattern N S × Pattern N S, ℝ))
    (x y : Pattern N B) :
    liftTest h D (x, y) = D (cut h x, cut h y) := rfl

theorem norm_liftTest_le (h : S ⊆ B) (D : C(Pattern N S × Pattern N S, ℝ)) :
    ‖liftTest h D‖ ≤ ‖D‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg D)).mpr fun p =>
    D.norm_coe_le_norm (cut h p.1, cut h p.2)

def readTest (k : Fin 3) (D : C(Pattern N S × Pattern N S, ℝ)) (t : ℤ) :
    C(SpinConfiguration N, ℝ) :=
  ⟨fun σ => D (rowAt k S t σ, rowAt k S (t + 1) σ),
    D.continuous.comp ((continuous_rowAt _ _ _).prodMk (continuous_rowAt _ _ _))⟩

theorem readTest_apply (k : Fin 3) (D : C(Pattern N S × Pattern N S, ℝ)) (t : ℤ)
    (σ : SpinConfiguration N) :
    readTest k D t σ = D (shiftRead S (Pi.single k t) σ, shiftRead S (Pi.single k (t + 1)) σ) :=
  rfl

theorem norm_readTest_le (k : Fin 3) (D : C(Pattern N S × Pattern N S, ℝ)) (t : ℤ) :
    ‖readTest k D t‖ ≤ ‖D‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg D)).mpr fun σ =>
    D.norm_coe_le_norm (rowAt k S t σ, rowAt k S (t + 1) σ)

theorem edge_eq_readTest (hβ : 0 ≤ β) (k : Fin 3) {L i j : ℕ} (h : S ⊆ face k L)
    (D : C(Pattern N S × Pattern N S, ℝ)) (τ : SpinConfiguration N) (hij : i + 1 + j = 2 * L) :
    (∫ z, liftTest h D z ∂((spin N (face k L) hβ).edge i j).toMeasure) =
      ∫ σ, readTest k D ((i : ℤ) - L) σ ∂(volumeLaw β (box L) 0 τ).toMeasure := by
  have he := edge_eq_volume hβ (face_flat k L) (-(L : ℤ)) i j τ (liftTest h D)
  rw [hij, column_face, show -(L : ℤ) + i = (i : ℤ) - L by omega] at he
  exact he.symm

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
end
