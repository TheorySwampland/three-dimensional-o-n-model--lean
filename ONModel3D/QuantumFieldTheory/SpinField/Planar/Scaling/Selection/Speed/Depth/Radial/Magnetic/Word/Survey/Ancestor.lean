module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Weight

/-! Single-layer finite-cube comparison for moving spin observations. One exterior density and the localized potentials serve all probes of the smaller cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Filter Finset WordJet PowerSeries
open Meet (window)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Sheet (N : ℕ) (A : Type) := ↥(box (4*N)) → A

def innerSheet (N : ℕ) (y : Sheet N A) : ↥(box (2*N)) → A :=
  fun i => y ⟨i.val,Critical.Cut.box_subset (by omega : 2*N ≤ 4*N) i.property⟩

structure LocalDensity (q : Letters A) (k N r : ℕ) (K : ℝ)
    (W : Sheet N A → Direction) (P : ↥(box N) → Sheet N A → Direction) : Prop where
  localTerms : WordJet.Shield.Potentials univ (entries q (box (4*N))) univ P k K
  outside : ∀ y z, (∀ i : ↥(box (4*N)), i.val ∉ box (N/2) → y i = z i) → W y = W z
  inside : ∀ u : ↥(box N), ∀ y z, (∀ i : ↥(box (4*N)), i.val - u.val ∈ box r → y i = z i) →
    P u y = P u z
  one : ∀ y, constantCoeff (W y) = 1
  moment : (∑ y, entries q (box (4*N)) y * testNorm k 1 (W y)^(k*4)) ≤ K

def Projects (q : Letters A) (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X)
    (k N : ℕ) (δ : ℝ) (W : Sheet N A → Direction)
    (P : ↥(box N) → Sheet N A → Direction) : Prop :=
  ∀ d ≤ k, ∀ f : (↥(box (2*N)) → A) → ℝ, (∀ y, |f y| ≤ 1) →
    |(∑ y, f y * U (box (2*N)) y s d (fun _ => x)) -
      ∑ y, entries q (box (4*N)) y * f (innerSheet N y) *
        coeff d (W y * WordJet.Shield.density univ P y)| ≤ δ

def Ancestor (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ) (q : ℕ → ℤ → Letters A)
    (U : ℤ → Reference.Expansion ℕ A X) : Prop :=
  ∀ k B : ℕ, 1 ≤ B → ∃ C > (0:ℝ), ∀ M : ℕ, ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*Meet.window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ x : X, ‖x‖ ≤ 1 →
      let N := ⌈Real.exp (B*Meet.window a s)⌉₊
      let r := ⌈(Meet.window a s)^2⌉₊
      ∃ W P, LocalDensity (q s i) k N r (Real.exp (C*Meet.window a s)) W P ∧
        Projects (q s i) (U i) s x k N (a s ^ M) W P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
