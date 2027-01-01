module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Tree

/-! Simultaneous reversal on the bottom and top letters leaves every finite block transition unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Critical hiding halfTurn
open Filter Finset PowerSeries WordJet Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {m j k s : ℕ} {S : Finset Site}
    {U : ℤ → Expansion ℕ A X} {l : Filter ℕ} {N : ℕ → ℕ}

open Meet.Erase (inputs rows)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Recovery.Letter.Restart.Symmetry (site)
open Meet.Restart.Layer (relabel)

variable {K : Channel (width m) A}

omit [Fintype A] in
theorem twice (β : Group3 →* Equiv.Perm A) (a : A) :
    β halfTurn (β halfTurn a) = a := by
  change (β halfTurn * β halfTurn) a = a
  rw [← map_mul,show halfTurn * halfTurn = 1 from rfl,map_one]
  rfl

theorem reverse_rule (h : Respects β K) (w : ↥K.cell → A) (a : A) :
    (K.rule (β halfTurn ∘ w)).mass (β halfTurn a) = (K.rule w).mass a := by
  let y : Site → A := fun z => if hz : z ∈ K.cell then w ⟨z,hz⟩ else a
  have he : K.input y 0 = w := by
    funext i
    simp only [Channel.input,smul_zero,zero_add,y,dite_eq_left i.property]
  have hd : (β halfTurn).symm = β halfTurn :=
    Equiv.ext fun z => (β halfTurn).symm_apply_eq.mpr (twice β z).symm
  have hu := h halfTurn y 0 a
  rw [show halfTurn.1 = 1 from rfl,map_one,hd] at hu
  have hy : relabel 1 (β halfTurn) y = β halfTurn ∘ y := by
    funext i
    change (β halfTurn).symm (y i) = β halfTurn (y i)
    rw [hd]
  rw [hy] at hu
  change (K.rule (β halfTurn ∘ K.input y 0)).mass (β halfTurn a) =
    (K.rule (K.input y 0)).mass a at hu
  rwa [he] at hu

theorem reverse_block (h : Respects β K) (S : Finset Site)
    (w : ↥(K.support S) → A) (z : ↥S → A) :
    (K.block S (β halfTurn ∘ w)).mass (β halfTurn ∘ z) = (K.block S w).mass z := by
  change (∏ i, (K.rule ((β halfTurn ∘ w) ∘ K.address i)).mass (β halfTurn (z i))) =
    ∏ i, (K.rule (w ∘ K.address i)).mass (z i)
  exact prod_congr rfl fun i _ => reverse_rule h _ _

theorem reverse_rows (h : Respects β K) (S : Finset Site)
    (n : ℕ) (w : ↥(inputs K S n) → A) (z : ↥S → A) :
    (rows K S n (β halfTurn ∘ w)).mass (β halfTurn ∘ z) =
      (rows K S n w).mass z := by
  induction n with
  | zero => exact reverse_block h _ _ _
  | succ n ih =>
    change (∑ y, (K.block (inputs K S n) (β halfTurn ∘ w)).mass y *
      (rows K S n y).mass (β halfTurn ∘ z)) =
      ∑ y, (K.block (inputs K S n) w).mass y * (rows K S n y).mass z
    symm
    refine Fintype.sum_equiv (flip (β halfTurn) ↥(inputs K S n)) _ _ fun y => ?_
    exact (congrArg₂ (· * ·) (reverse_block h (inputs K S n) w y) (ih y)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
