module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Transpose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Propagator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Rung

/-! Pass a commuting action through an absolutely summable matrix series using its actual scalar entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Finset Network Network.Flow
open Slot (Block)
open scoped Classical Ring

variable {κ : Type} [Fintype κ] {m : ℕ}
    {T : Block κ} {π : Equiv.Perm (Fin m)} {σ : Fin m → ℝ}

theorem commute_sum {A : Block κ} (a : ℕ → Block κ)
    (h : ∀ n, Commute T (a n)) (hs : ∀ i j, HasSum (fun n => entry i j (a n)) (entry i j A)) :
    Commute T A := by
  change T.comp A = A.comp T
  refine matrix_ext fun i j => ?_
  rw [entry_comp,entry_comp]
  have h₁ := hasSum_sum (s := univ) fun k _ => (hs k j).mul_left (entry i k T)
  have h₂ := hasSum_sum (s := univ) fun k _ => (hs i k).mul_right (entry k j T)
  refine h₁.unique (h₂.congr_fun fun n => ?_)
  rw [← entry_comp,← entry_comp]
  exact congrArg (entry i j) (h n).eq

theorem entries (A : Block κ) (h : Commute T A)
    {B : κ × κ → ℝ} (he : ∀ i j, B (i,j) = entry i j A) : Crosses T B :=
  of_entries he h

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

theorem weighted (A : κ × κ → ℝ) (B : ℕ → Block κ) (a : ℕ → ℝ)
    (h : ∀ n, Commute T (B n))
    (hs : ∀ i j, HasSum (fun n => a n * entry i j (B n)) (A (i,j))) : Crosses T A := by
  let L := matrix (bounded A)
  have he (i j) : A (i,j) = entry i j L := by rw [show L = matrix (bounded A) from rfl,entry_matrix,bounded_finite]
  refine entries L (commute_sum (fun n => a n • B n)
    (fun n => (h n).smul_right (a n)) ?_) he
  intro i j
  simp only [← he,map_smul,smul_eq_mul]
  exact hs i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
