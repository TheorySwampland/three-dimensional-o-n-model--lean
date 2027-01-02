module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Solve

/-! A fixed source gives a fixed transposed response. Only the orthogonality of the band action and the forward equation are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Finset Network Network.Flow
open Slot (Block)
open scoped Classical Ring

variable {κ : Type} [Fintype κ] {m : ℕ}
    {T : Block κ} {π : Equiv.Perm (Fin m)} {σ : Fin m → ℝ}

def back (A : κ × κ → ℝ) (y : κ → ℝ) (j : κ) :=
  ∑ i, A (i,j) * y i

theorem pair (A : κ × κ → ℝ) (x y : κ → ℝ) :
    (∑ j, back A y j * x j) = ∑ i, y i * times A x i := by
  simp only [back,times,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Crosses.back_fixed {A : κ × κ → ℝ} (h : Crosses T A)
    (ho : Orthogonal T) (hs : Function.Surjective T) {y : κ → ℝ} (hy : T y = y) :
    T (back A y) = back A y := by
  have he (x : κ → ℝ) :
      (∑ i, T (back A y) i * T x i) = ∑ i, back A y i * T x i := by
    rw [ho,pair,pair,← h x]
    have hh := ho y (times A x)
    rw [hy] at hh
    exact hh.symm
  funext i
  obtain ⟨x,hx⟩ := hs (Pi.single i 1)
  simpa [hx,Pi.single_apply] using he x

theorem principal {K : Block (κ ⊕ Fin m)} (h : Commute (outside T π σ) K) :
    Crosses T (fun q => entry (.inl q.1) (.inl q.2) K) := by
  intro x
  have hv := vector h (show T x = (1:ℝ) • T x from (one_smul _ _).symm)
  simp only [one_smul,solve_apply] at hv
  exact hv

theorem of_entries {A : κ × κ → ℝ} {L : Block κ}
    (ha : ∀ i j, A (i,j) = entry i j L) (h : Commute T L) : Crosses T A := by
  have he (x) : times A x = L x := by
    funext i
    rw [times,apply_eq_sum]
    exact sum_congr rfl fun j _ => congrArg (· * x j) (ha i j)
  intro x
  rw [he,he]
  exact congrArg (fun K : Block κ => K x) h.eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
