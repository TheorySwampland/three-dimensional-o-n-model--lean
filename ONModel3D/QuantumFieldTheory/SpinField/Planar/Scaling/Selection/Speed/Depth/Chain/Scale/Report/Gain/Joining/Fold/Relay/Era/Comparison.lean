module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Bound

/-! The same polynomial lower cutoff controls every recovered lower coefficient and all omitted columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Finset PowerSeries WordJet Lag Network
open Real (exp)
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] {S : System Ω κ}
    {B R σ : ℝ} {X : Ω → Direction} {j n k : ℕ} {F : Flow.Frame κ}

def Compared (S : System Ω κ) (B R : ℝ) (X : Ω → Direction) (n j k : ℕ)
    (F : Flow.Frame κ) (Y : Band.Field κ) :=
  ∀ i ≤ n, ∀ b q, q ≤ k →
    |coeff q (S.column B R X i b) - Y j ((n-i)*F.long) b q| ≤ exp (-1*j)

def MeasuredLevels (n j k : ℕ) (F : Flow.Frame κ) (Y : Band.Field κ) (σ : ℝ) :=
  ∀ u : Fin (n+1), ∀ b q, q ≤ k → |Y j (Band.rung F 0 n u) b q| ≤ exp (σ*j)

variable {Y : Band.Field κ}

theorem MeasuredLevels.bound (h : MeasuredLevels n j k F Y σ)
    (h₀ : Compared S B R X n j k F Y)
    (ha : exp (-1*j) + exp (σ*j) ≤ exp (4*σ*j)) :
    ∀ i ≤ n, ∀ b q, q ≤ k → |coeff q (S.column B R X i b)| ≤ exp (4*σ*j) := by
  intro i hi b q hq
  have hm := h ⟨i,Nat.lt_succ_of_le hi⟩ b q hq
  rw [Band.rung,zero_add] at hm
  exact restored (h₀ i hi b q hq) hm ha

theorem Compared.last (h : Compared S B R X n j k F Y) (b : κ) :
    |coeff k (observed S B R (S.outside n b) X n) - Y j 0 b k| ≤ exp (-1*j) := by
  have ht := h n le_rfl b k le_rfl
  rw [Nat.sub_self,zero_mul] at ht
  exact ht

theorem Compared.delay (h : Compared S B R X n j k F Y) {i : ℕ} (hi : i ≤ n)
    (b : κ) {q : ℕ} (hq : q ≤ k) :
    |value S B R X n i b q - Y j (i*F.long) b q| ≤ exp (-1*j) := by
  have ht := h (n-i) (Nat.sub_le ..) b q hq
  rw [Nat.sub_sub_self hi] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
