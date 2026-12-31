module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Deep

/-! Only a tilt known before the first transition is allowed. Equality of
conditional expectations then persists for the actual finite history law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I Ω T B : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {K : Ordered I A Ω} {σ : Ω}

open Recovery.Letter (Word)
open Recovery.Layer.Band (Tree)
open Tree (extent combine group)
open Carrier.Balance (batch weave)

variable [Fintype B] {m i k N : ℕ} {H : ℕ → Site → Word B m → Law B}
    {L : ℕ → ℕ} {Y : ℕ → (∀ i, A i) → Site → B}

def Mixture (K : Ordered I A Ω) (l : ℕ) (p : (∀ i, A i) → ℝ) : Prop :=
  ∀ f g : (∀ i, A i) → ℝ, (∀ w, f w ∈ Set.Icc 0 1) → (∀ w, g w ∈ Set.Icc 0 1) →
    (∀ σ (u : (∀ i, A i) → ℝ), (∀ x y, Earlier K l x y → u x = u y) →
      (K.law σ).mean (fun w => u w * f w) = (K.law σ).mean (fun w => u w * g w)) →
    (∑ w, p w * f w) = ∑ w, p w * g w

variable {p : (∀ i, A i) → ℝ}

def first (Y : ℕ → (∀ i, A i) → Site → B) (i m k N : ℕ) (w : (∀ i, A i)) :=
  group B N (extent m k) (layer Y i (combine N (extent m k)) w)

def pair (Y : ℕ → (∀ i, A i) → Site → B) (i m k N : ℕ) (w : (∀ i, A i)) :=
  weave (first Y i m k N w) (layer Y (i+k+1) N w)

theorem draw (h : Covered K H Y L i k N) (hl : Monotone L)
    (hm : Mixture K (L i) p)
    (he : ∀ x y, Earlier K (L i) x y → first Y i m k N x = first Y i m k N y)
    (g : Word (Word B (extent m k) × B) N → ℝ) (hg : ∀ y, g y ∈ Set.Icc 0 1) :
    (∑ w, p w * g (pair Y i m k N w)) =
      ∑ w, p w * (update H i k (first Y i m k N w)).mean
        (fun z => g (weave (first Y i m k N w) z)) := by
  refine hm _ _ (fun w => hg _) (fun w =>
    ⟨Law.mean_nonneg _ (fun _ => (hg _).1),Law.mean_le _ (fun _ => (hg _).2)⟩) ?_
  intro σ u hu
  have ht := predict h hl σ (fun w z => u w * g (weave (first Y i m k N w) z))
    (fun x y hxy => by rw [he x y hxy,hu x y hxy])
  simp only [Law.mean_const_mul] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
