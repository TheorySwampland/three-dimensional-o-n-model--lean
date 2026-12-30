module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Band
import Mathlib.Tactic.Linarith

/-! The reference spectrum has a fixed gap above zero. Use multiples of the empty word to remove its vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open Critical hiding halfTurn
open Stress.Insertion.Radial
open Stress.Shear (emptyWord)
open Stress.Shear.Positive (vacuum)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped InnerProductSpace

variable {I : Type*} {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {l : Filter I} {a : ∀ i, Label → H i} {v : ∀ i, H i} {W : ∀ i, Submodule ℝ (H i)}

variable {Q : FieldLaw 2} {Δ B : ℝ} (s : Spectrum Q Δ)
local notation "K" => normalizedKernel Q

include s

theorem vacuum_removal {γ δ : ℝ} (hB : 1 < B) (hγ : 0 < γ) (h₁ : γ < δ)
    (hgap : Eliminate.low Q Δ δ = Eliminate.low Q Δ 0)
    (hv : ∀ᶠ i in l, a i blank = v i) :
    Removal (radial K Δ B) (reference Q Δ) ((B⁻¹)^γ)
        (Silent l (fun i => evaluate (a i)) v fun _ => ⊤) := by
  refine removal_of_band s hB (hγ.trans h₁).le hgap
    (Real.rpow_lt_rpow_of_exponent_gt (inv_pos.mpr (one_pos.trans hB))
      (inv_lt_one_of_one_lt₀ hB) h₁) ?_
  intro d hd x hx
  have hd' : d = 0 := le_antisymm hd.2 hd.1
  subst d
  let b := ⟪x,vacuum K Δ⟫_ℝ
  refine subset_closure ⟨Finsupp.single blank b,?_,(reference_blank Q Δ b).trans (s.empty x hx).symm⟩
  change Silent l (fun i => evaluate (a i)) v (fun _ => ⊤) _
  filter_upwards [hv] with i hi y _ hy
  rw [evaluate_single,hi,real_inner_smul_left,hy,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
