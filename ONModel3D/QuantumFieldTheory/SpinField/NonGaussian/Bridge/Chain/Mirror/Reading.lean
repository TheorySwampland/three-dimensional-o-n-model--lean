module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Reading

/-! The mixed reading of a magnetic window and a list of double windows is one expectation over the spins. The magnetic window may carry signs, and each double window contributes the cosine of twice the angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Occupation Panel
open StatisticalMechanics.LeeYang (mean)
open StatisticalMechanics.LayerBridge.Capacity (mean_add mean_const_mul)
open StatisticalMechanics.PhaseDiagram
open Prediction hiding unit mean
open Projection
open Probe (field field_continuous signs tap pairing doubled)
open scoped ComplexConjugate
variable {I E J : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype J] [DecidableEq J]
  {g : Graph I E} {w q : I → ℝ} {W : J → I → ℝ} {S : Finset J} {k : ℕ}

/-- A double window in the spin variables. -/
def dial (V q : I → ℝ) (σ : I → Spin 2) :=
  ∑ y, V y * ((Clone.amplitude q (XY.points I σ) y)^2).re

omit [Fintype I] [DecidableEq I] in
theorem continuous_amplitude (q : I → ℝ) (y : I) :
    Continuous (fun σ : I → Spin 2 => Clone.amplitude q (XY.points I σ) y) :=
  continuous_const.mul (continuous_subtypeVal.comp
    ((continuous_apply y).comp (XY.points I).continuous))

omit [DecidableEq I] in
theorem continuous_dial (V q : I → ℝ) : Continuous (dial V q) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul
    (Complex.continuous_re.comp ((continuous_amplitude q y).pow 2))

theorem atom_double (x : I) (p n : I → ℕ) (q : I → ℝ) (σ : I → Spin 2) :
    atom q (p+double x) n σ + atom q p (n+double x) σ =
      2 * ((Clone.amplitude q (XY.points I σ) x)^2).re * atom q p n σ := by
  rw [atom,atom,atom,double,← add_assoc,← add_assoc,show unit x = Clone.single x from rfl,
    Clone.term_left,Clone.term_left,Clone.term_right,Clone.term_right]
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

omit [Fintype J] in
theorem signs_atom (Y : J → I) (S : Finset J) (p n : I → ℕ) (q : I → ℝ) (σ : I → Spin 2) :
    signs Y S (fun p n => atom q p n σ) p n =
      (∏ j ∈ S, ((Clone.amplitude q (XY.points I σ) (Y j))^2).re) * atom q p n σ := by
  induction S using Finset.induction_on generalizing p n with
  | empty => simp [signs,doubled]
  | insert j S hj ih =>
    rw [Probe.signs_insert Y hj,ih,ih,← mul_add,atom_double,Finset.prod_insert hj]
    ring

omit [DecidableEq I] in
theorem average_prod [Nonempty I] (W : J → I → ℝ) (S : Finset J) (G : J → I → ℝ) :
    Panel.average W S (fun Y => ∏ j ∈ S, G j (Y j)) = ∏ j ∈ S, ∑ y, W j y * G j y := by
  have he (Y : J → I) : (∏ j, Panel.weight W S j (Y j)) * ∏ j ∈ S, G j (Y j) =
      ∏ j, Panel.weight W S j (Y j) * (if j ∈ S then G j (Y j) else 1) := by
    rw [Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.univ_inter]
  rw [Panel.average,Finset.sum_congr rfl fun Y _ => he Y,
    ← Fintype.prod_sum (fun j y => Panel.weight W S j y * (if j ∈ S then G j y else 1)),
    ← Finset.prod_subset (Finset.subset_univ S)]
  · exact Finset.prod_congr rfl fun j hj => Finset.sum_congr rfl fun y _ => by
      simp only [Panel.weight,ite_eq_left hj]
  · intro j _ hj
    simp [Panel.weight,ite_eq_right hj,Fintype.card_ne_zero]

/-- Expectation form of the mixed reading, for a magnetic window with arbitrary signs. -/
theorem mixed_mean [Nonempty I] (g : Graph I E) (w : I → ℝ) (k : ℕ) (W : J → I → ℝ)
    (S : Finset J) (q : I → ℝ) :
    Panel.mixed g w k W S q = mean (LY.energy g q)
      (fun σ => field w q σ^(2*k) * ∏ j ∈ S, dial (W j) q σ) / pairing k := by
  have h := (LY.admits g q).1
  have hc (p n : I → ℕ) : Continuous (fun σ => field w q σ^(2*k) * atom q p n σ) :=
    ((field_continuous w q).pow _).mul (continuous_atom ..)
  have hs (Y : J → I) : Probe.mixed g w k Y S q = mean (LY.energy g q)
      (fun σ => field w q σ^(2*k) *
        ∏ j ∈ S, ((Clone.amplitude q (XY.points I σ) (Y j))^2).re) / pairing k := by
    rw [Probe.mixed]
    simp only [signs,Probe.moment]
    simp_rw [div_eq_mul_inv _ (pairing k)]
    rw [← Finset.sum_mul,div_eq_mul_inv,mul_right_comm]
    congr 1
    have hl := linear_sum _ h S.powerset (fun _ => ((2:ℝ)^S.card)⁻¹)
      (F := fun U σ => field w q σ^(2*k) *
        atom q (0+doubled Y U) (0+doubled Y (S \ U)) σ) (fun U => hc _ _)
    rw [Finset.sum_mul]
    simp_rw [mul_comm _ ((2:ℝ)^S.card)⁻¹]
    rw [← hl]
    congr 1
    funext σ
    have ha := signs_atom Y S 0 0 q σ
    have h1 : atom q 0 0 σ = 1 := by simp [atom,Clone.term]
    rw [h1,mul_one] at ha
    rw [← ha,signs,mul_div_assoc',Finset.mul_sum,div_eq_inv_mul,Finset.mul_sum]
  unfold Panel.mixed Panel.average
  simp_rw [hs,← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  have hp (Y : J → I) : Continuous (fun σ => field w q σ^(2*k) *
      ∏ j ∈ S, ((Clone.amplitude q (XY.points I σ) (Y j))^2).re) := ((field_continuous w q).pow _).mul (continuous_finsetProd _ fun j _ =>
      Complex.continuous_re.comp ((continuous_amplitude q (Y j)).pow 2))
  refine (linear_sum _ h Finset.univ (fun Y : J → I => ∏ j, Panel.weight W S j (Y j))
    (F := fun Y σ => field w q σ^(2*k) *
      ∏ j ∈ S, ((Clone.amplitude q (XY.points I σ) (Y j))^2).re) hp).symm.trans ?_
  congr 1
  funext σ
  have ha := average_prod W S (fun _ y => ((Clone.amplitude q (XY.points I σ) y)^2).re)
  unfold Panel.average at ha
  unfold dial
  rw [← ha,Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
