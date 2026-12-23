module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result

/-! The variance and the fourth order shortage are monotone in the window on every finite graph. For the shortage this uses the sign of each labelled four-point deficit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory
open Projection (shortage)
open StatisticalMechanics.PhaseDiagram.XY
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Graph I E}
  {w u q : I → ℝ} {c : ℝ}

omit [DecidableEq I] in
theorem variance_window (g : Graph I E) (hw : 0 ≤ w) (h : w ≤ u) (q : I → ℝ) :
    variance g w q ≤ variance g u q :=
  Finset.sum_le_sum fun a _ => mul_le_mul (h a)
    (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (h b) (response_nonneg ..))
    (spread_nonneg g hw q a) ((hw a).trans (h a))

omit [DecidableEq I] in
theorem variance_smul (g : Graph I E) (c : ℝ) (w q : I → ℝ) :
    variance g (c • w) q = c^2 * variance g w q := by
  simp only [variance,spread,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The labelled deficit of two positive and two negative legs. -/
def gap (g : Graph I E) (i j k l : I) :=
  response g 1 i k * response g 1 j l + response g 1 i l * response g 1 j k -
    Sector.residual g 1 (Pi.single i 1+Pi.single j 1) (Pi.single k 1+Pi.single l 1)

theorem gap_nonneg (g : Graph I E) (i j k l : I) : 0 ≤ gap g i j k l := by
  have h := fourier_four_wick g g.nonneg i j k l
  have hr (a b : I) : response g 1 a b = fourier g.charge g.coupling (evaluation a / evaluation b) := by
    rw [← Sector.residual_single,Sector.residual_one,Current.monomial_single,Current.monomial_single,
      pow_one,pow_one]
  rw [gap,Sector.residual_one,Current.monomial_mul,Current.monomial_mul]
  simp only [Current.monomial_single,pow_one,hr]
  linarith only [h]

def fourfold (w : I → ℝ) (f : I → I → I → I → ℝ) :=
  ∑ i, w i * ∑ j, w j * ∑ k, w k * ∑ l, w l * f i j k l

omit [DecidableEq I] in
theorem fourfold_mono {f : I → I → I → I → ℝ} (hf : ∀ i j k l, 0 ≤ f i j k l) (hw : 0 ≤ w)
    (h : w ≤ u) : fourfold w f ≤ fourfold u f := by
  have hn {f : I → ℝ} (hf : 0 ≤ f) : 0 ≤ ∑ i, w i * f i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)
  have hm {f h' : I → ℝ} (hf : 0 ≤ f) (hh : f ≤ h') : ∑ i, w i * f i ≤ ∑ i, u i * h' i :=
    Finset.sum_le_sum fun i _ => mul_le_mul (h i) (hh i) (hf i) ((hw i).trans (h i))
  exact hm (fun i => hn fun j => hn fun k => hn fun l => hf i j k l) fun i =>
    hm (fun j => hn fun k => hn fun l => hf i j k l) fun j =>
      hm (fun k => hn fun l => hf i j k l) fun k => hm (fun l => hf i j k l) fun _ => le_rfl

omit [DecidableEq I] in
theorem fourfold_smul (c : ℝ) (w : I → ℝ) (f : I → I → I → I → ℝ) :
    fourfold (c • w) f = c^4 * fourfold w f := by
  simp only [fourfold,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem shortage_sum (g : Graph I E) (w : I → ℝ) :
    2 * shortage g w 1 = fourfold w (gap g) := by
  have hv : fourfold w (fun i j k l => response g 1 i k * response g 1 j l) = variance g w 1^2 := by
    rw [sq,variance,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [spread,spread,show (w i * ∑ b, w b * response g 1 i b) * (w j * ∑ b, w b * response g 1 j b) =
      w i * (w j * ((∑ b, w b * response g 1 i b) * ∑ b, w b * response g 1 j b)) by ring,Finset.sum_mul_sum]
    refine congrArg (w i * ·) (congrArg (w j * ·) (Finset.sum_congr rfl fun k _ => ?_))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hv' : fourfold w (fun i j k l => response g 1 i l * response g 1 j k) = variance g w 1^2 := by
    rw [← hv]
    refine Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (Finset.sum_congr rfl fun j _ =>
      congrArg (w j * ·) ?_)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hr : fourfold w (fun i j k l =>
      Sector.residual g 1 (Pi.single i 1+Pi.single j 1) (Pi.single k 1+Pi.single l 1)) = raw g w 2 1 := by
    simp only [raw,Sector.labelSum_succ,Sector.labelSum_zero,zero_add,fourfold]
    refine Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (Finset.sum_congr rfl fun j _ =>
      congrArg (w j * ·) (Finset.sum_congr rfl fun k _ => congrArg (w k * ·)
        (Finset.sum_congr rfl fun l _ => ?_)))
    rw [add_comm (Pi.single i 1),add_comm (Pi.single k 1)]
  have hs : fourfold w (gap g) = variance g w 1^2 + variance g w 1^2 - raw g w 2 1 := by
    rw [← hr]
    nth_rw 2 [← hv']
    rw [← hv]
    simp only [fourfold,gap,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hs,shortage,family]
  norm_num [Nat.factorial]
  ring

theorem shortage_window (g : Graph I E) (hw : 0 ≤ w) (h : w ≤ c • u) :
    shortage g w 1 ≤ c^4 * shortage g u 1 := by
  have hm := fourfold_mono (gap_nonneg g) hw h
  rw [fourfold_smul,← shortage_sum,← shortage_sum] at hm
  linarith only [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
