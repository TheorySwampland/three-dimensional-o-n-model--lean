module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Rotate.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Grid

/-! A neutral word is unchanged by the quarter turn because all
its signed circle characters have total exponent zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

open Thermal.Infrared
open Thermal.Dose.Neutral.Fourier (sign)
open scoped ComplexConjugate

theorem stable_letter {m : ℕ} {q : Fin m → Bool} (hq : Thermal.Dose.Neutral.Fourier.charge q = 0)
    (Ω : Finset Site) (x : Fin m → Ω) : Stable (Replica.cosine (letter q Ω x)) := by
  intro σ
  let z := fun i : Site => XY.point (σ i)
  let w := fun i : Site => XY.point (rotateConfig turn σ i)
  have he (i : Site) : w i = phase * z i := XY.point_rotate phase (σ i)
  have ht : letter q Ω x w = phase ^ Thermal.Dose.Neutral.Fourier.charge q * letter q Ω x z := by
    have hp (I : Finset (Fin m)) :
        phase ^ (∑ i ∈ I, sign (q i)) = ∏ i ∈ I, phase ^ sign (q i) := by
      induction I using Finset.induction_on with
      | empty => rw [Finset.sum_empty,Finset.prod_empty,zpow_zero]
      | @insert i I hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add,ih]
    rw [Thermal.Dose.Neutral.Fourier.charge,hp]
    have hp' (f : Fin m → Replica.Word) (v : Site → Circle) (I : Finset (Fin m)) :
        (∏ i ∈ I, f i) v = ∏ i ∈ I, f i v := by
      induction I using Finset.induction_on with
      | empty => simp
      | @insert i I hi ih =>
        rw [Finset.prod_insert hi,Finset.prod_insert hi,ContinuousMonoidHom.mul_apply,ih]
    rw [letter,hp',hp']
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : q i
    · rw [ite_eq_left hi,sign,ite_eq_left hi,zpow_one]
      exact he (x i)
    rw [ite_eq_right hi,sign,ite_eq_right hi,zpow_neg,zpow_one]
    change (w (x i).val)⁻¹ = phase⁻¹ * (z (x i).val)⁻¹
    rw [he,mul_inv]
  change XY.re (letter q Ω x w) = XY.re (letter q Ω x z)
  rw [ht,hq,zpow_zero,one_mul]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
