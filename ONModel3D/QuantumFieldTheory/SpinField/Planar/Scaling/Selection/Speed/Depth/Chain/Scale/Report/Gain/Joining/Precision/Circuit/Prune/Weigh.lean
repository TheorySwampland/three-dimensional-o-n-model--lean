module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Site

/-! A tested scalar with a bound on price-weighted atoms has the corresponding norm bound on arbitrary signed measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open scoped Classical

variable {I : Type} [DecidableEq I] {P : I → Type} [∀ i, MeasurableSpace (P i)]
    {Ω : Type} [MeasurableSpace Ω] {c : ℝ}

set_option maxHeartbeats 850000

theorem weigh {f : N Ω → ℝ} (hf : Tested f) (hc : 0 ≤ c)
    (p : Ω → ℝ) (hp : ∀ z, 0 < p z) (ht : ∀ z, |f (p z • N.dirac z)| ≤ p z * c)
    (x : N Ω) : |f x| ≤ ‖x‖ * c := by
  obtain ⟨T,hT⟩ := hf
  have he : ‖T‖ ≤ c := by
    refine (Table.norm_le hc).mpr fun z => ?_
    have hb := ht z
    rw [hT,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,
      abs_mul,abs_of_pos (hp z)] at hb
    rw [Real.norm_eq_abs]
    exact le_of_mul_le_mul_left hb (hp z)
  rw [hT,← Real.norm_eq_abs]
  exact (N.norm_pair x T).trans (mul_le_mul_of_nonneg_left he (norm_nonneg x))

theorem jointly {E : Type} [Fintype E] (k : E → ℝ) (f : E → N Ω → ℝ)
    (hf : ∀ i, Tested (f i)) : Tested (fun x => ∑ i, k i * f i x) := by
  choose q hq using hf
  refine ⟨∑ i, k i • q i,fun x => ?_⟩
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
