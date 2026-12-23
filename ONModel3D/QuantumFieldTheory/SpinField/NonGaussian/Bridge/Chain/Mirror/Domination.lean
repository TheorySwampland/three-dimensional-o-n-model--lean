module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Interpolate

/-! Magnetic windows with signs. The reading is homogeneous, it is polynomial along each line of windows, and it is bounded by the reading of any nonnegative window above the absolute values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open MeasureTheory Occupation Panel
open StatisticalMechanics.LeeYang (mean projection)
open StatisticalMechanics.LayerBridge.Capacity (mean_add mean_const_mul)
open StatisticalMechanics.PhaseDiagram
open Prediction hiding unit mean
open Projection
open Probe (field field_continuous signs tap pairing doubled)
variable {I E J : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype J] [DecidableEq J]
  {g : Graph I E} {w v q : I → ℝ} {W : J → I → ℝ} {S : Finset J} {k : ℕ} {T : Table I}

omit [DecidableEq I] in
theorem field_add (w v q : I → ℝ) (σ : I → Spin 2) :
    field (w+v) q σ = field w q σ + field v q σ := by
  unfold Probe.field projection profile
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]

omit [DecidableEq I] in
theorem field_smul (c : ℝ) (w q : I → ℝ) (σ : I → Spin 2) :
    field (c • w) q σ = c * field w q σ := by
  unfold Probe.field projection profile
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  ring

theorem mixed_smul [Nonempty I] (g : Graph I E) (c : ℝ) (w : I → ℝ) (k : ℕ) (W : J → I → ℝ)
    (S : Finset J) (q : I → ℝ) :
    Panel.mixed g (c • w) k W S q = c^(2*k) * Panel.mixed g w k W S q := by
  rw [mixed_mean,mixed_mean,← mul_div_assoc,← mean_const_mul]
  simp only [field_smul,mul_pow,mul_assoc]

theorem mixed_line [Nonempty I] (g : Graph I E) (w v : I → ℝ) (k : ℕ) (W : J → I → ℝ)
    (S : Finset J) (q : I → ℝ) :
    Poly (2*k) (fun x => Panel.mixed g (w+x • v) k W S q) := by
  have h := (LY.admits g q).1
  let P (σ : I → Spin 2) := ∏ j ∈ S, dial (W j) q σ
  have hP : Continuous P := continuous_finsetProd _ fun j _ => continuous_dial ..
  let c (m : ℕ) := mean (LY.energy g q)
    (fun σ => field w q σ^m * field v q σ^(2*k-m) * P σ)
  have he (x : ℝ) : Panel.mixed g (w+x • v) k W S q =
      ∑ m ∈ Finset.range (2*k+1), x^(2*k-m) * (((2*k).choose m:ℝ) * c m / pairing k) := by
    rw [mixed_mean]
    have hl := linear_sum _ h (Finset.range (2*k+1))
      (fun m => x^(2*k-m) * ((2*k).choose m:ℝ))
      (F := fun m σ => field w q σ^m * field v q σ^(2*k-m) * P σ)
      (fun m => (((field_continuous w q).pow m).mul ((field_continuous v q).pow _)).mul hP)
    have hs : (fun σ => field (w+x • v) q σ^(2*k) * ∏ j ∈ S, dial (W j) q σ) =
        fun σ => ∑ m ∈ Finset.range (2*k+1), x^(2*k-m) * ((2*k).choose m:ℝ) *
          (field w q σ^m * field v q σ^(2*k-m) * P σ) := by
      funext σ
      rw [field_add,field_smul,add_pow,Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by unfold P; rw [mul_pow]; ring
    rw [hs,hl,Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp_rw [he]
  refine Poly.sum _ fun m _ => ?_
  have h₁ := ((Poly.line 0 1).pow (2*k-m)).mul
    (Poly.const (((2*k).choose m:ℝ) * c m / pairing k))
  simp only [zero_add,mul_one] at h₁
  exact h₁.mono (by omega)

omit [Fintype E] in
theorem tap_dominated (hv : ∀ i, |v i| ≤ w i) (hT : ∀ p n, 0 ≤ T p n q) (k : ℕ)
    (p n : I → ℕ) : |((tap v)^[k] T) p n q| ≤ ((tap w)^[k] T) p n q := by
  induction k generalizing p n with
  | zero => exact (abs_of_nonneg (hT p n)).le
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Probe.tap_apply,Probe.tap_apply,
      ContinuousMap.sum_apply,ContinuousMap.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,
      active,active,ContinuousMap.add_apply,ContinuousMap.add_apply]
    exact mul_le_mul (hv x) ((abs_add_le _ _).trans (add_le_add (ih _ _) (ih _ _)))
      (abs_nonneg _) ((abs_nonneg _).trans (hv x))

/-- Signs on the magnetic window cannot increase a reading. -/
theorem mixed_dominated (g : Graph I E) (hv : ∀ i, |v i| ≤ w i) (k : ℕ) (hW : 0 ≤ W)
    (S : Finset J) (hq : 0 ≤ q) :
    |Panel.mixed g v k W S q| ≤ Panel.mixed g w k W S q := by
  have hb (p n : I → ℕ) : 0 ≤ base g p n q := by
    simpa [Probe.table] using Probe.positive g q [] p n q hq le_rfl
  have hz := vacuum_pos g q
  have hp := Probe.pairing_pos k
  have ht (Y : J → I) : |Probe.mixed g v k Y S q| ≤ Probe.mixed g w k Y S q := by
    rw [Probe.mixed,Probe.mixed,signs,signs,abs_div,abs_of_pos (show (0:ℝ) < 2^S.card by positivity)]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun U _ => ?_)) (by positivity)
    rw [abs_div,abs_div,abs_of_pos hz,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (tap_dominated hv hb _ _ _) hz.le) hp.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Y _ => ?_)
  have hn : 0 ≤ ∏ j, Panel.weight W S j (Y j) :=
    Finset.prod_nonneg fun j _ => weight_nonneg hW _ _ _
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (ht Y) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
