module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Ancestor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Conditional

/-! Compare two translated homogeneous coefficients on the same finite sheet after revealing its outer ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Finset Filter Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Word.Survey (Sheet innerSheet)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : ℕ}

def read (U : Reference.Expansion ℕ A X) (s k : ℕ) (x : X) (v : Site)
    {S : Finset Site} (f : (↥S → A) → ℝ) :=
  ∑ y : ↥(StatisticalMechanics.move v S) → A,
    f (crop (z := v) (W := S) Subset.rfl y) * U (StatisticalMechanics.move v S) y s k (fun _ => x)

def w (U : Reference.Expansion ℕ A X) (s k : ℕ) (x : X) (e : Site)
    {S : Finset Site} (f : (↥S → A) → ℝ) :=
  read U s k x e f - read U s k x 0 f

variable [MeasurableSpace A]

def curtain (N : ℕ) (y : Sheet N A) :=
  fun j : {j : ↥(box (4*N)) // j.val ∉ box (N/2)} => y j.val

def predict (q : Letters A) (N : ℕ) (f : (↥(box (2*N)) → A) → ℝ) (y : Sheet N A) :=
  ∑ z, WordJet.Shield.kernel univ (entries q (box (4*N))) (curtain N) y z *
    f (innerSheet N z)

def Restores (q : Letters A) (U : Reference.Expansion ℕ A X) (s k : ℕ) (x : X)
    (e : Site) (N : ℕ) (δ : ℝ) :=
  ∀ f : (↥(box (2*N)) → A) → ℝ, (∀ y, |f y| ≤ 1) →
    |w U s k x e (f ∘ innerSheet N) - w U s k x e (predict q N f)| ≤ δ

open Meet (window)
open Real (exp)

def Samples (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ) (U : ℤ → Reference.Expansion ℕ A X) :=
  ∀ k p B M : ℕ, 1 ≤ B → ∃ D : ℕ, B ≤ D ∧ ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∃ h : ℕ, exp (B*window a s) ≤ h ∧ (h:ℝ) ≤ exp (D*window a s) ∧
      ∀ x : X, ‖x‖ ≤ 1 → ∀ n : ℕ, (n:ℝ) ≤ exp (B*window a s) →
      ∀ f : (↥(box n) → A) → ℝ, (∀ y, |f y| ≤ 1) → ∀ e : Site, ‖e‖ ≤ 1 →
      ∀ j ≤ p, |w (U i) s k x ((j*h) • e) f| ≤ a s^M

def Close (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ) (U : ℤ → Reference.Expansion ℕ A X)
    (k : ℕ) :=
  ∀ B M : ℕ, 1 ≤ B → ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ n : ℕ, (n:ℝ) ≤ exp (B*window a s) →
    ∀ f : (↥(box n) → A) → ℝ, (∀ y, |f y| ≤ 1) →
    ∀ v : Site, ‖v‖ ≤ exp (B*window a s) → |w (U i) s k x v f| ≤ a s^M

def Omitted (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ) (q : ℕ → ℤ → Letters A)
    (U : ℤ → Reference.Expansion ℕ A X) (k : ℕ) :=
  ∀ B M : ℕ, 1 ≤ B → ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ e : Site, ‖e‖ ≤ 1 →
      Restores (q s i) (U i) s k x e ⌈exp (B*window a s)⌉₊ (a s^M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
