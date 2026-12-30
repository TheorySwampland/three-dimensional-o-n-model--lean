module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Removal

/-! The odd part of a word list, together with any vacuum coefficient, vanishes on centered even readings. -/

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

/-- The simultaneous sign change on the coefficients of point words. -/
def turn (p : Combination) : Combination :=
  p.sum fun w x => Finsupp.single w (x * (-1:ℝ)^w.val.length)

theorem reference_turn {Q : FieldLaw 2} {Δ : ℝ} (s : Spectrum Q Δ) (p : Combination) :
    reference Q Δ (turn p) = action s.system s.orthogonal halfTurn (reference Q Δ p) := by
  rw [turn,Finsupp.sum,map_sum]
  change _ = action _ _ _ (∑ w ∈ p.support, p w • Eliminate.pointVector Q Δ w)
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [reference,evaluate_single,map_smul,Eliminate.pointVector,action_half,smul_smul]

theorem inner_turn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Label → E} {y : E} (h : ∀ w : Label, Odd w.val.length → ⟪a w,y⟫_ℝ = 0)
    (p : Combination) : ⟪evaluate a (turn p),y⟫_ℝ = ⟪evaluate a p,y⟫_ℝ := by
  rw [turn,Finsupp.sum,map_sum]
  change _ = ⟪∑ w ∈ p.support, p w • a w,y⟫_ℝ
  rw [sum_inner,sum_inner]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [evaluate_single,real_inner_smul_left,real_inner_smul_left]
  rcases Nat.even_or_odd w.val.length with hw|hw
  · rw [hw.neg_one_pow,mul_one]
  rw [h w hw,mul_zero,mul_zero]

variable {I : Type*} {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {l : Filter I} {a : ∀ i, Label → H i} {v : ∀ i, H i} {W : ∀ i, Submodule ℝ (H i)}

/-- All we require of the common sign is orthogonality of odd
point words to the chosen even subspace. -/
def Parity (l : Filter I) (a : ∀ i, Label → H i) (v : ∀ i, H i)
    (W : ∀ i, Submodule ℝ (H i)) : Prop :=
  ∀ᶠ i in l, a i blank = v i ∧ ∀ w : Label, Odd w.val.length → ∀ y ∈ W i, ⟪a i w,y⟫_ℝ = 0

theorem Parity.silent (h : Parity l a v W) (p : Combination) (b : ℝ) :
    Silent l (fun i => evaluate (a i)) v W
      ((1/2:ℝ) • (p-turn p + Finsupp.single blank b)) := by
  filter_upwards [h] with i hi y hy hz
  rw [map_smul,map_add,map_sub,evaluate_single,hi.1,real_inner_smul_left,inner_add_left,
    inner_sub_left,inner_turn (fun w hw => hi.2 w hw y hy),real_inner_smul_left,hz,
    sub_self,mul_zero,add_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
