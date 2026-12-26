module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Diagonal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Separated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Green
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Fee

/-! A strict interval for the normalized limiting entries gives a
closed interval for every positive average on the two compact images.
The mesh threshold is independent of the averaging plans. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Scaling Scaling.Collision Filter
open Estimate (Pair green)
open Gram (physical)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {E D : Set Pair} {P Q : Pair}

theorem transfer (h : Quad.Data ν S z μ Δ α) {p q s t a b : ℝ}
    (hE : IsCompact E) (hD : IsCompact D)
    (hi : ∀ T ∈ E, ∀ U ∈ D, Gram.Distinct (p • P) (q • Q) (s • T) (t • U))
    (he : ∀ T ∈ E, ∀ U ∈ D, a < Ordered.normed (physical ν z) Δ α p s t q P T U Q ∧
      Ordered.normed (physical ν z) Δ α p s t q P T U Q < b)
    (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (ht : 0 < t) :
    ∀ᶠ k in atTop, ∀ W V : Plan, W.Inside k ((fun x : Pair => s • x) '' E) →
      V.Inside k ((fun x : Pair => t • x) '' D) →
      let r := form ν z k (p • P) (q • Q) W V /
        (Ordered.fee Δ α p q * (green Δ s)^2 * (green Δ t)^2)
      a ≤ r ∧ r ≤ b := by
  let L := Ordered.fee Δ α p q * (green Δ s)^2 * (green Δ t)^2
  have hL : 0 < L := mul_pos (mul_pos (Ordered.fee_pos Δ α hp hq)
    (pow_pos (Estimate.green_pos Δ hs) _)) (pow_pos (Estimate.green_pos Δ ht) _)
  have hc := (hE.image (by fun_prop : Continuous fun x : Pair => s • x)).prod
    (hD.image (by fun_prop : Continuous fun x : Pair => t • x))
  have hentry : ∀ X ∈ (fun x : Pair => s • x) '' E, ∀ Y ∈ (fun x : Pair => t • x) '' D,
      Gram.Distinct (p • P) (q • Q) X Y ∧
      Gram.entry (physical ν z) (p • P) (q • Q) X Y ∈ Set.Ioo (a*L) (b*L) := by
    rintro _ ⟨T,hT,rfl⟩ _ ⟨U,hU,rfl⟩
    obtain ⟨hl,hu⟩ := he T hT U hU
    exact ⟨hi T hT U hU, (lt_div_iff₀ hL).mp hl, (div_lt_iff₀ hL).mp hu⟩
  have hgrid := Estimate.off_diagonal h hc
    (fun X hX => (hentry X.1 hX.1 X.2 hX.2).1) isOpen_Ioo
    (fun X hX => (hentry X.1 hX.1 X.2 hX.2).2)
  filter_upwards [hgrid] with k hk W V hw hv
  have hf := form_between ν z (P := p • P) (Q := q • Q) hw hv (l := a*L) (r := b*L)
    (fun X hX Y hY => hk (X,Y) ⟨hX,hY⟩)
  exact ⟨(le_div_iff₀ hL).mpr hf.1, (div_le_iff₀ hL).mpr hf.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
