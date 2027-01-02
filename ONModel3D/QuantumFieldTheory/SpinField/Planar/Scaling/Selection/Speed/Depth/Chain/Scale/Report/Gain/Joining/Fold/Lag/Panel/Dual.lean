module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Polynomial

/-! Test the differentiated substitution by one norming signed row. Its uniform estimate follows from the unit-direction bound on the same panel without summing over words in the bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset Module WordJet PowerSeries Reference Actual
open Recovery.Letter (Word)
open Reverse (normAt)
open Potential
open scoped Classical

variable {Ω : Type} [Fintype Ω] {I X : Type} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {x y : X} {n : ℕ} {E : ℝ}
    (b : Basis I ℝ X) {T : FormalMultilinearSeries ℝ X X}

theorem row_sum (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (f : Ω → ℝ) :
    L f = ∑ w, L (fun y => if y = w then 1 else 0) * f w := by
  let e := fun (w y : Ω) => if y = w then (1:ℝ) else 0
  have he : f = ∑ w, f w • e w := by
    ext y
    simp [e,Finset.sum_apply]
  conv_lhs => rw [he]
  rw [map_sum]
  exact sum_congr rfl fun w _ => (L.map_smul _ _).trans (mul_comm ..)

theorem dual (ht : T 0 = 0) (hE : 0 ≤ E) (L : (Ω → ℝ) →ₗ[ℝ] ℝ)
    {f : Ω → I → X → Direction}
    (hg : ∀ w i, Arm.Graded (f w i))
    (hf : ∀ a i, i ≤ n → ∀ z, ‖z‖ ≤ 1 → |L (fun w => coeff i (f w a z))| ≤ E)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |L (fun w => coeff n (pull b T (f w) x y))| ≤ pullPrice b T n * E := by
  let c := fun (w : Ω) => L (fun y => if y = w then 1 else 0)
  let g := fun w i z => C (c w) * f w i z
  have h₀ (w i) : Arm.Graded (g w i) := (Arm.Graded.constant _).mul (hg w i)
  have h₁ (a i) (hi : i ≤ n) (z : X) (hz : ‖z‖ ≤ 1) :
      |coeff i (∑ w, g w a z)| ≤ E := by
    have h := hf a i hi z hz
    rw [row_sum] at h
    simp only [map_sum,g,coeff_C_mul]
    exact h
  have h := pull_bound b T (f := fun a z => ∑ w, g w a z) hE h₁ hx hy
  rw [pull_sum b ht g h₀] at h
  have he (w : Ω) : pull b T (g w) x y = C (c w) * pull b T (f w) x y :=
    pull_mul b ht _ _ (hg w) x y
  rw [row_sum]
  simp only [map_sum,he,coeff_C_mul] at h
  exact h

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {M k : ℕ}

theorem pulled (ht : T 0 = 0) (hk : 0 < k) (hE : 0 ≤ E)
    {f : Word A M → I → X → Direction}
    (hg : ∀ w i, Arm.Graded (f w i))
    (hf : ∀ a, ∀ z, ‖z‖ ≤ 1 →
      Potential.Posterior.Envelope p n k E (fun w => f w a z))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    normAt p k (fun w => coeff n (pull b T (f w) x y)) ≤ pullPrice b T n * E := by
  obtain ⟨L,hL,he⟩ := Potential.Posterior.norming p hk
    (fun w => coeff n (pull b T (f w) x y))
  rw [← he]
  apply (le_abs_self _).trans
  refine dual b ht hE L hg ?_ hx hy
  intro a i hi z hz
  have hl := hL M le_rfl (fun w => coeff i (f w a z))
  rw [pow_zero,mul_one,one_mul] at hl
  exact hl.trans (hf a z hz i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
