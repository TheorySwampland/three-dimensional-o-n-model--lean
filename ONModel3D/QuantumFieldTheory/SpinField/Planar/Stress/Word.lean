module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Expansion

/-!
# Cubic components of a finite word

Both calibrations use the same expanded words. Only the scalar factors
change. The expansion holds at every tuple of centers, so it also holds
for differences whose intermediate tuples lie outside a given compact set.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (translate)

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ) (z : Spacing → Spacing)
    {D : Calibration} {l : Part → ℝ} {a : ℕ → Spacing} {n : ℕ} {s : Fin n → Slot}

/-- Each product in a word of allowed slots is integrable, even for coincident centers. -/
theorem integrable_word_product (hs : ∀ i, Allowed D a (s i)) (k : ℕ) (x : Fin n → Site) :
    Integrable (fun σ => ∏ i, reading Δ B z D (a k) k (s i) (translate (x i) σ)) ν.toMeasure :=
  (IsBoundedObservable.prod
    (fun i σ => reading Δ B z D (a k) k (s i) (translate (x i) σ))
    (fun i => (reading_bounded Δ B z (a k) k (hs i)).translate (x i))).integrable ν

/-- In the original calibration, each tensor has two components and the spin and probe
slots have one contributing summand each. -/
theorem differences_word_split (hs : ∀ i, Allowed D a (s i))
    (k : ℕ) (I : List (Fin n × Fin 3)) (x : Fin n → Site) :
    differences (a k) I (word ν Δ B z D (a k) k s) x =
      ∑ b : Fin n → Bool, (∏ i, slotWeight (s i) (b i)) *
        differences (a k) I (word ν Δ B z D (a k) k (fun i => slotPart (s i) (b i))) x :=
  differences_word_expansion ν Δ B z (a k) k (fun i => slotPart (s i))
    (fun i => slotWeight (s i)) (fun i => reading_split D Δ B z (a k) k (s i))
    (fun b => integrable_word_product ν Δ B z (fun i => allowed_slotPart (hs i) (b i)) k) I x

/-- Constant normalization changes each component by a scalar independent of the centers.
All finite differences still use the same physical step. -/
theorem differences_word_change (hD : ∀ c n, 0 < D.factor c n)
    (hs : ∀ i, Allowed D a (s i)) (k : ℕ) (I : List (Fin n × Fin 3)) (x : Fin n → Site) :
    differences (a k) I (word ν Δ B z (constantNormalization D l) (a k) k s) x =
      ∑ b : Fin n → Bool, (∏ i, slotRatio D l (a k) k (s i) (b i)) *
        differences (a k) I (word ν Δ B z D (a k) k (fun i => slotPart (s i) (b i))) x :=
  differences_word_expansion ν Δ B z (a k) k (fun i => slotPart (s i))
    (fun i => slotRatio D l (a k) k (s i)) (fun i => reading_change hD Δ B z (a k) k (s i))
    (fun b => integrable_word_product ν Δ B z (fun i => allowed_slotPart (hs i) (b i)) k) I x

/-- The measured word itself is obtained by the empty list of position differences. -/
theorem word_split (hs : ∀ i, Allowed D a (s i)) (k : ℕ) (x : Fin n → Site) :
    word ν Δ B z D (a k) k s x =
      ∑ b : Fin n → Bool, (∏ i, slotWeight (s i) (b i)) *
        word ν Δ B z D (a k) k (fun i => slotPart (s i) (b i)) x :=
  differences_word_split ν Δ B z hs k [] x

/-- The same component words with their new coefficients give the constant normalization. -/
theorem word_change (hD : ∀ c n, 0 < D.factor c n)
    (hs : ∀ i, Allowed D a (s i)) (k : ℕ) (x : Fin n → Site) :
    word ν Δ B z (constantNormalization D l) (a k) k s x =
      ∑ b : Fin n → Bool, (∏ i, slotRatio D l (a k) k (s i) (b i)) *
        word ν Δ B z D (a k) k (fun i => slotPart (s i) (b i)) x :=
  differences_word_change ν Δ B z (l := l) hD hs k [] x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
