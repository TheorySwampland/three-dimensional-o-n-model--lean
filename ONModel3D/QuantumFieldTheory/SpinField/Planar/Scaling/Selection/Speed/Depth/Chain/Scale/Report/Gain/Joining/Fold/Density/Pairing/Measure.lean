module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The disjoint private draws have a product conditional law. After cutting the two physical boxes each nonnegative factor costs its own free absolute mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Critical NonGaussian MeasureTheory Finset Stress.Fixed Stress.Fixed.Construction
open TreeJet WordJet
open Recovery.Letter (Sensor)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {S : Finset Site} {D E : Set Site} {m n L k : ℕ} {p q : Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {T : Kernel (↥S → A) I} {U : Kernel (↥S → A) J}
    {C r δ η H e : ℝ} {f : I → Direction} {g : J → Direction}

theorem physical (h : TwoBox ν C) (hv : Measured P ν Q)
    (ht : T.Uses D) (hu : U.Uses E) (hd : Disjoint D E)
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hT : T.Housed P p m) (hU : U.Housed P q n)
    (hs : Disjoint (StatisticalMechanics.move p (box (4*m))) (StatisticalMechanics.move q (box (4*n))))
    (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ∑ z, Q.charge (T.join U) z * (a z.1 * b z.2) ≤
      C * ((T.reference P p m m).mean a * (U.reference P q n n).mean b) := by
  rw [T.reference_pos P p hm m a ha,U.reference_pos P q hn n b hb]
  have he : (∑ z, Q.charge (T.join U) z * (a z.1 * b z.2)) =
      ∫ σ, T.value P a σ * U.value P b σ ∂ν.toMeasure := by
    rw [← show (T.join U).value P (fun z => a z.1 * b z.2) =
         fun σ => T.value P a σ * U.value P b σ from Kernel.value_join P ht hu hd a b,
      Kernel.value_mass _ P Q hv]
    simp only [Model.charge,Model.mass,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have hc (z : Site) (σ : SpinConfiguration 2) : StatisticalMechanics.shift (-z) (StatisticalMechanics.shift z σ) = σ := by
    funext x
    change σ (z + (-z + x)) = σ x
    rw [add_neg_cancel_left]
  have hh := h hm hn hs _ _ (T.shifted_bounded P p a) (U.shifted_bounded P q b)
    (hT a) (hU b)
  simp only [Kernel.shifted,Function.comp_apply,hc] at hh
  rw [he]
  exact (le_abs_self _).trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
