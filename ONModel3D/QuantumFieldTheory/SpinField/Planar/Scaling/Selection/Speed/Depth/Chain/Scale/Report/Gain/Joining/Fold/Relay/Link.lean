module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Mark.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Reuse the physical one-step comparison with an arbitrary insertion and no error in the closed row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open scoped Classical
namespace System

variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J]
    {V : Finset Site} {k n j : ℕ} {r q δ γ ε η M M₀ K H B W ξ : ℝ}
    {S : System (↥V → A) κ} {T : Kernel (↥V → A) J} {P : Kernel (↥V → A) I}
    {D : Scalar.Charge I} {E : Scalar.Charge J}
    {f : I → Direction} {U Z : Set Site}
    {X : (↥V → A) → Direction}
    {L R : κ → Menu (↥V → A)}
    {G : κ → κ → ℝ}

def Measured (S : System (↥V → A) κ) (j : ℕ) (T : Kernel (↥V → A) J)
    (P : Kernel (↥V → A) I) (k : ℕ) (r δ γ ε η K H : ℝ)
    (Z U : Set Site) (G : κ → κ → ℝ) (L R : κ → Menu (↥V → A)) : Prop :=
  Mark.Reading S.law T P k r δ γ ε η K H Z U id (S.slots j) (S.wall j) G L R

def Connected (S : System (↥V → A) κ) (j : ℕ) (T : Kernel (↥V → A) J)
    (P : Kernel (↥V → A) I) (k n : ℕ) (r η B M₀ : ℝ) (Z : Set Site)
    (X : (↥V → A) → Direction) (D : Scalar.Charge I) (E : Scalar.Charge J) (f : I → Direction) :=
  Mark.Link S.law T P k n r η B 0 M₀ Z id (S.slots j) (S.wall j) (Cut.Program.word {X}) D E f

theorem connect (S : System (↥V → A) κ) (j : ℕ) (hB : 1 ≤ B)
    (h : Prediction S.law k r Z P X f (B^n) (η*n*B^n))
    (hf : S.law.fare P k r f ≤ M₀ * D.mass k r f)
    (hm : E.mean (S.law.average T P (fun i => testNorm k r (f i))) ≤
      M₀ * D.mass k r f + η*B^n) :
    S.Connected j T P k n r η B M₀ Z X D E f := by
  refine ⟨hB,le_rfl,?_,?_,hf,hm⟩
  · rwa [single]
  intro i
  rw [S.row_exact,show (S.wall j).outside i = Cut.Program.word {S.outside j i} from rfl,
    S.single,S.single,sub_self,map_zero,zero_mul,mul_zero]

theorem closed_bound
    (h : S.Measured j T P k r δ γ ε η K H Z U G L R)
    (ht : Mark.Tuning M₀ M H K δ γ ε) (he : 0 ≤ η)
    (a : S.Connected j T P k n r η B M₀ Z X D E f)
    (ha : Mark.allowance η H K 0 B n ≤ B^n) (i : κ) :
    testNorm k r (S.law.law (S.outside j i * X)) ≤ (M+2)*B^n := by
  have h₀ := Mark.compare h ht he a i
  have h₁ := Mark.exterior h ht a i
  have hu : D.mass k r f ≤ B^n := D.mean_bound a.paired.bound
  have hp := D.mass_pos k r f
  have hm := zero_le_one.trans (ht.first.trans ht.level)
  rw [S.row_exact] at h₀
  refine le_trans (b := testNorm k r (S.law.law (S.outside j i * X) - (R i).exterior S.law P f) +
    testNorm k r ((R i).exterior S.law P f)) ?_ ?_
  · exact (congrArg (testNorm k r) (sub_add_cancel _ _).symm).trans_le (map_add_le_add ..)
  linarith only [h₀,h₁,ha,mul_le_mul_of_nonneg_left hu hm,
    mul_le_of_le_one_left hp (ht.room.2.trans (by norm_num)),hu]

end System

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
