module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Seed.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Restore radius one on the actual report and all guarded tests. The loss is paid once for the whole finite word, after the requested test height and accuracy are known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed

open Critical Network Finset WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_move_box)
open Density.Outward (Place)
open Lag.Endcap
open Lag.Endcap.Template (Leg Locations)
open Lag.Endcap.Locality (Packed)
open Relay.Layout (domain)
open Real (exp log)
open scoped Classical Topology

variable {κ A I X : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m C k j s n d l q r : ℕ} {p : I → Site} {z c : Site}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X} {x : X} {H M ε : ℝ}

open Relay.Era.Middle (Agrees)

variable {J : ℕ} {S : Finset Site} {Q : Model (↥S → A)}
    {X₀ Y : (↥S → A) → Direction} {D : Set Site} {σ L B : ℝ}

def Prepared (K : Channel (width m) A) (Q : Model (↥S → A)) (J j k : ℕ)
    (D : Set Site) (X₀ : (↥S → A) → Direction) (B σ H M : ℝ) : Prop :=
  (∀ z, testNorm k 1 (X₀ z) ≤ exp (B*j)) ∧
  ∃ (Y : Type) (_ : Fintype Y) (T : Kernel (↥S → A) Y) (v : Y → Direction),
    Nonempty (Entry.Bundle K J (2*Entry.cost 2 J) Dᶜ T) ∧
    (∀ i, testNorm k 1 (v i) ≤ exp (σ*j)) ∧
    Agrees Q k D (exp (H*j)) (exp (-M*j)) X₀ (report T v)

theorem test (he : 0 < ε) (hu : ε ≤ 1)
    (h : Pair Q k (Arm.test ε k j) Dᶜ X₀ Y B (exp (-(M+H+1)*j))) :
    Agrees Q k D (exp (H*j)) (exp (-M*j)) X₀ Y := by
  intro Z hz
  have hc : Guard k (Arm.test ε k j) D Z (exp (H*j)) :=
    ⟨hz.nonneg,hz.region,fun y => (norm_scale (Real.exp_pos _).le (test_le he k j)
      k (Z y)).trans (hz.bound y)⟩
  refine (Expense.restore he k j _).trans ((mul_le_mul_of_nonneg_left
    (h.test disjoint_compl_left hc) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) j)]

theorem budget (hJ : 1 ≤ J) :
    J * Entry.cost 1 J ≤ 2 * Entry.cost 2 J := by
  change J*J^15 ≤ 2*J^27
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right hJ (by decide : 15+1 ≤ 27)).trans
    (Nat.le_mul_of_pos_left _ (by decide))

theorem prepare (hJ : 1 ≤ J) (he : 0 < ε) (hu : ε ≤ 1)
    (hs : ε + L ≤ σ)
    (h : Lag.Endcap.Locality.Packed K Q J 1 k (Arm.test ε k j) Dᶜ X₀ (exp (B*j))
      (exp (-(M+H+1)*j)) (exp (L*j))) :
    Prepared K Q J j k D X₀ (B+1) σ H M := by
  refine ⟨Template.original he hu h,?_⟩
  obtain ⟨I,hI,P,f,⟨hp⟩,ht,hf⟩ := h
  refine ⟨I,hI,P,f,⟨hp.mono (Set.Subset.refl _) (budget hJ)⟩,?_,test he hu ht.link⟩
  intro i
  refine (Expense.restore he k j _).trans ((mul_le_mul_of_nonneg_left (hf i)
    (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,← add_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Seed
end
