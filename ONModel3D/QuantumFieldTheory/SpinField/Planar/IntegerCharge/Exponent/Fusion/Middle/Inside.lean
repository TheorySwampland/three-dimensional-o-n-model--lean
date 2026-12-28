module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup

/-! Project the four nested limits onto consecutive pairs of radii.
The inner endpoint is held fixed until both mediators and the outer
endpoint have reached their limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Filter
open Weak (End)

theorem inside_ne (Z A B D : End) : (inside Z A B D).NeBot :=
  Weak.product_neBot Z.path (Weak.join (Weak.join A.path B.path) D.path)

theorem inside_ratios (Z A B D : End) :
    Ratios (inside Z A B D) (fun x => x.1⁻¹) (fun x => x.2.1.1⁻¹)
      (fun x => x.2.1.2⁻¹) (fun x => x.2.2⁻¹) (Z.ratio A) (A.ratio B) (B.ratio D) where
  pos := by
    simp only [inside, eventually_curry_iff, inv_pos]
    exact Z.pos.mono fun _ hz => A.pos.mono fun _ ha =>
      B.pos.mono fun _ hb => D.pos.mono fun _ hd => ⟨hz, ha, hb, hd⟩
  left := by
    intro E he
    change ∀ᶠ z in Z.F, ∀ᶠ a in A.F, a / z ∈ E at he
    change ∀ᶠ z in Z.F, ∀ᶠ a in A.F, ∀ᶠ _ in B.F, ∀ᶠ _ in D.F, z⁻¹ / a⁻¹ ∈ E
    simp only [inv_div_inv]
    exact he.mono fun _ hz => hz.mono fun _ ha =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => ha
  middle := by
    intro E he
    change ∀ᶠ a in A.F, ∀ᶠ b in B.F, b / a ∈ E at he
    change ∀ᶠ _ in Z.F, ∀ᶠ a in A.F, ∀ᶠ b in B.F, ∀ᶠ _ in D.F, a⁻¹ / b⁻¹ ∈ E
    simp only [inv_div_inv]
    exact Eventually.of_forall fun _ => he.mono fun _ ha =>
      ha.mono fun _ hb => Eventually.of_forall fun _ => hb
  right := by
    intro E he
    change ∀ᶠ b in B.F, ∀ᶠ d in D.F, d / b ∈ E at he
    change ∀ᶠ _ in Z.F, ∀ᶠ _ in A.F, ∀ᶠ b in B.F, ∀ᶠ d in D.F, b⁻¹ / d⁻¹ ∈ E
    simp only [inv_div_inv]
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
