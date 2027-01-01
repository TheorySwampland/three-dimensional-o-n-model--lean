module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Match
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The absolute price uses only a fixed coefficient increase for the real correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Filter Finset Real WordJet PowerSeries Network TreeJet TreeJet.Physical
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer erase row)
open scoped Classical Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {δ η M K A₀ C b₀ D q : ℝ}

variable {inside : κ → J → ℝ} {outside : κ → (I → ℝ) → ℝ}
    (h : Matched ν Q T R P z B m M δ η F G inside outside)
    (he : Height.Effective e ν A₀ C b₀ B m F G)
local notation "H" => Cut.Lattice.gate e ν F G
local notation "W" => Scalar.sweep Q T R H inside outside
local notation "V" => T.reference P z m (B*m)
local notation "U" => R.reference P z n m

include h he

theorem entry_price (hδ : δ ≤ 1) (f : I → ℝ) (i : κ) :
    |matrix H (fun j => outside j f) i| ≤
      span κ*((2*(C+1)+1)*prediction (R.shifted P z f) m) := by
  refine matrix_le he (fun j => ?_) i
  let X := input h.source f
  have hx := entry_le he X j
  have hy := h.row f j
  have hz := mul_le_mul_of_nonneg_right hδ (prediction_nonneg (R.shifted P z f) m)
  change |entry ν G X j| ≤ (2*C+1)*prediction (R.shifted P z f) m at hx
  have hu := abs_sub (entry ν G X j) (entry ν G X j - outside j f)
  rw [sub_sub_cancel] at hu
  linarith only [hu,hx,hy,hz,prediction_nonneg (R.shifted P z f) m]

theorem local_price (hδ : δ ≤ 1) (f : I → ℝ) :
    (V).absMean ((W) f) ≤ (V).absMean (Q.average T R f) +
      Fintype.card κ * ((span κ*((2*(C+1)+1)*(U).outer f))*M) := by
  let x := fun j => outside j f
  let p := span κ*((2*(C+1)+1)*(U).outer f)
  have hm (i) : |matrix H x i| ≤ p := entry_price h he hδ f i
  apply sub_le_iff_le_add'.mp
  unfold Scalar.Charge.absMean Scalar.Charge.mean
  rw [← sum_sub_distrib]
  let Z := Fintype.card κ * (p*M)
  refine le_trans (b := ∑ j, (V).μ j * Z) (sum_le_sum fun j _ => ?_) ?_
  · rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ ((V).positive j)
    change |Q.average T R f j - ∑ i, matrix H x i * inside i j| - |Q.average T R f j| ≤ Z
    apply sub_le_iff_le_add'.mpr
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
      (abs_mul ..).trans_le (mul_le_mul (hm i) (h.cap i j) (abs_nonneg _)
        ((abs_nonneg _).trans (hm i)))).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul]))
  rw [← sum_mul,Scalar.Charge.total,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
