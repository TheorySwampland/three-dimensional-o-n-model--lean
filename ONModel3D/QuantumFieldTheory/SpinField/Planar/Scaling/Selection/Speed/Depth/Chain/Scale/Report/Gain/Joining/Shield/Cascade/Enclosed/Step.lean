module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One mirror at twice the support radius controls every mirror in a shell transfer. The factor of expansion is any positive real number. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian MeasureTheory Filter Real
open Construction
open Shell (mirror mirror_nonneg)
open Construction.Displacement (InBox mirror_antitone)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p B C : ℝ}

theorem enclosed_step (hν : IsFreeBoundaryState betaChi ν)
    (hp : 0 < p) (hB : 0 ≤ B) (ht : Shell.Transfers ν p B) :
    ∀ᶠ r : ℕ in atTop, ∀ L : ℕ, 2*r ≤ L →
      ∀ t > (0:ℝ), t*r ≤ L → ∀ Y, IsBoundedObservable Y → DependsOn Y (box r : Set Site) →
      ∀ M Z : ℝ, prediction Y r ≤ M → mirror ν Y (2*r) ≤ Z →
      prediction Y L ≤ B * (t^(-p) * M + Z) := by
  filter_upwards [ht,eventually_gt_atTop 0] with r hh hr L hL t h₀ hd Y hb hs M Z hu hz
  have hy : InBox ν r Y := by
    obtain ⟨hf,U,hU⟩ := hb
    exact ⟨hf,MemLp.of_bound hf.aestronglyMeasurable U
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hU σ)),hs⟩
  have hZ := (mirror_nonneg ..).trans hz
  have h₁ : (r:ℝ)^p ≤ (L:ℝ)^p * t^(-p) := by
    rw [Real.rpow_neg h₀.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos h₀ p),
      ← Real.mul_rpow (Nat.cast_nonneg r) h₀.le,mul_comm (r:ℝ)]
    exact Real.rpow_le_rpow (by positivity) hd hp.le
  have h₂ := hh L hL Y hb hs ((L:ℝ)^p * Z) (by positivity)
    (fun i hi hi' => mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg i)
      (Nat.cast_le.mpr hi') hp.le)
      ((mirror_antitone hν hy (by omega) hi).trans hz) (mirror_nonneg ..) (by positivity))
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_of_mul_le_mul_left (h₂.trans ?_) (Real.rpow_pos_of_pos hl p)
  calc
    _ ≤ B * ((L:ℝ)^p * t^(-p) * M + (L:ℝ)^p * Z) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul h₁ hu
        (prediction_nonneg ..) (by positivity)) le_rfl) hB
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
