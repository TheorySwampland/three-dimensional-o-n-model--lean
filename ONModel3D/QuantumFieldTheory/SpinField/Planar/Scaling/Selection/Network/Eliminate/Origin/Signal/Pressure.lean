module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Pressure.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Exponential control of the actual signal under the free law and
under the absolute inner-wall prediction. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Outside Pressure scalar signal outside_control signal_continuous window)
open Equator.Rigid (axialUnit)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2

private theorem decompose {m A s : ℕ} (u : Fin m → Site → SpinSpace 2)
    (ℓ : StrongDual ℝ (Fin m → ℝ)) (σ : Ω) :
    ℓ (signal A s u σ) =
      ∑ j : Fin 2, scalar (window A s) (fun x => ℓ (fun i => u i x j)) j σ := by
  rw [Gap.Report.linear_signal id 1 A s u ℓ]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ContactGrid.window scalar
  refine Finset.sum_congr rfl fun x _ => ?_
  change Gap.Report.scale id 1 *
    (ℓ (fun i => u i x j) / Gap.Report.scale id 1) * (σ x).val j = _
  rw [mul_div_cancel₀ _ (Gap.Report.scale_pos id 1).ne']

/-- The same signal has uniformly bounded directional exponential moments
with the absolute wall prediction and with the constant weight. -/
theorem pressure {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {a : ℕ → Spacing} {r : ℕ → ℕ} {K R M : ℝ} {m : ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hr : Tendsto r atTop atTop) (X : ∀ i, Wall.Test (r i))
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)
    (u : ℕ → Fin m → Site → SpinSpace 2) (s : ℕ → ℕ)
    (hu : ∀ᶠ i in atTop, ∀ j x, x ∈ window 256 (s i) →
      ‖u i j x‖ ≤ K * ((a i).val ^ 3 * (axialUnit hν (a i)).val))
    (hwindow : ∀ᶠ i in atTop, ∀ x ∈ window 256 (s i),
      x ∉ box (8 * r i) ∧ ‖position (a i) x‖ ≤ R) :
    Pressure ν (fun i => gibbsAverage (box (r i - 1)) (X i).val)
        (fun i => signal 256 (s i) (u i)) ∧
      Pressure ν (fun _ _ => 1) (fun i => signal 256 (s i) (u i)) := by
  let P (i : ℕ) := gibbsAverage (box (r i - 1)) (X i).val
  let Y (i : ℕ) := signal 256 (s i) (u i)
  obtain ⟨D, hD, hd⟩ := outside_control hν Current.bounded_twist
  have h (ℓ : StrongDual ℝ (Fin m → ℝ)) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
        (∫ σ, |P i σ| * Real.exp (2 * |ℓ (Y i σ)|) ∂ν.toMeasure) ≤ C ∧
        (∫ σ, |(1 : ℝ)| * Real.exp (2 * |ℓ (Y i σ)|) ∂ν.toMeasure) ≤ C := by
    let k := max 1 M
    let A := ‖ℓ‖ * max 0 K
    obtain ⟨B, hB, hb⟩ := form_bound hν hS hp ha hl A R
    let E := 4 * Real.exp (4 ^ 2 * B)
    have hk : 1 ≤ k := le_max_left _ _
    have hE : 0 < E := mul_pos (by norm_num) (Real.exp_pos _)
    refine ⟨D * k * E, mul_pos (mul_pos hD (zero_lt_one.trans_le hk)) hE, ?_⟩
    filter_upwards [hr.eventually hd, hr.eventually_ge_atTop 1, hx, hu, hwindow, hb]
      with i hi hri hxi hui hw hbi
    obtain ⟨q, hcut, hq⟩ := hi
    let V := window 256 (s i)
    let c (j : Fin 2) (x : Site) := ℓ (fun k => u i k x j)
    let g := (a i).val ^ 3 * (axialUnit hν (a i)).val
    let H : Observable := fun σ => Real.exp (2 * |ℓ (Y i σ)|)
    have hg : 0 ≤ g := mul_nonneg (pow_nonneg (a i).property.le _) (axialUnit hν (a i)).property.le
    have hK : 0 ≤ max 0 K := le_max_left _ _
    have hcoef (j : Fin 2) (x : Site) (hx' : x ∈ V) : |c j x| ≤ A * g := by
      have hb' : ‖fun k => u i k x j‖ ≤ max 0 K * g := by
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK hg)).mpr fun k => ?_
        exact (PiLp.norm_apply_le (u i k x) j).trans
          ((hui k x hx').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg))
      rw [← Real.norm_eq_abs]
      change ‖ℓ (fun k => u i k x j)‖ ≤ (‖ℓ‖ * max 0 K) * g
      rw [mul_assoc]
      exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg ℓ))
    have hfrm (j : Fin 2) : spinForm ν V (fun x => |c j x|) ≤ B :=
      hbi V (c j) (fun x hx' => (hw x hx').2) (hcoef j)
    have hqE : (∫ σ, H σ ∂q.toMeasure) ≤ E := by
      have he := hq.two hν (fun x hx' => (hw x hx').1) hB.le hfrm
      simp only [H, Y, decompose]
      exact he
    have hH : IsBoundedObservable H := .of_continuous
      (continuous_const.mul (ℓ.continuous.comp (signal_continuous _ _ _)).abs).rexp
    have ho : DependsOn H {x | x - (0 : Site) ∉ box (8 * r i)} := by
      intro σ τ he
      refine congrArg (fun y => Real.exp (2 * |ℓ y|)) (funext fun j => ?_)
      unfold Y signal
      exact Finset.sum_congr rfl fun x hx' => by
        rw [he x (show x - (0 : Site) ∉ box (8 * r i) by
          rw [sub_zero]
          exact (hw x hx').1)]
    have hz (σ : Ω) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
      funext x
      simp [QFTInfra.Lattice.MaximalCorrelation.translate]
    have hHabs (σ : Ω) : |H σ| = H σ := abs_of_pos (Real.exp_pos _)
    have hP : IsBoundedObservable (P i) := (X i).property.1.gibbsAverage _
    have hdep : DependsOn (P i) (cubeWall (r i) : Set Site) :=
      wall_dependsOn hri (X i).property.1.1 (X i).property.2
    have hpaid := hcut (P i) H hP hdep hH ho
    simp only [hz, hHabs] at hpaid
    have hpred : (∫ σ, |P i σ| ∂(freeCube (r i)).toMeasure) ≤ k :=
      ((prediction_wall (X i).property.1.1 (r i)).symm.trans_le hxi).trans (le_max_right _ _)
    have hplain := hcut (fun _ => 1) H (.of_continuous continuous_const)
      (fun _ _ _ => rfl) hH ho
    simp only [hHabs, abs_one, one_mul, integral_const, probReal_univ, one_smul, mul_one] at hplain
    refine ⟨hpaid.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hpred hD.le) hqE
      (integral_nonneg fun _ => (Real.exp_pos _).le) (mul_nonneg hD.le (zero_le_one.trans hk))), ?_⟩
    simp only [abs_one, one_mul]
    exact hplain.trans ((mul_le_mul_of_nonneg_left hqE hD.le).trans
      (mul_le_mul_of_nonneg_right ((mul_one D).symm.trans_le
        (mul_le_mul_of_nonneg_left hk hD.le)) hE.le))
  constructor
  · intro ℓ
    obtain ⟨C, hC, he⟩ := h ℓ
    exact ⟨C, hC, he.mono fun _ hi => hi.1⟩
  · intro ℓ
    obtain ⟨C, hC, he⟩ := h ℓ
    exact ⟨C, hC, he.mono fun _ hi => hi.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
