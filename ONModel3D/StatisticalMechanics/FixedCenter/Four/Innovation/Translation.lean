module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Product
import Mathlib.Tactic

/-! Cameron–Martin formula for the finite mesh. The likelihood is written in
the original increment coordinates, including both signs of the translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology NNReal

variable {ι : Type} [Fintype ι] {m : ℕ} {Δ : ℝ}

def pairing (v W : Sample m ι) : ℝ := ∑ j, ∑ i, v j i * W j i

def exponent (Δ : ℝ) (v : Sample m ι) (r : ℝ) (W : Sample m ι) : ℝ :=
  r / Δ * pairing v W - (r^2 / (2*Δ)) * pairing v v

theorem continuous_exponent (Δ : ℝ) (v : Sample m ι) (r : ℝ) :
    Continuous (exponent Δ v r) := by
  unfold exponent pairing
  fun_prop

theorem single_shift (hΔ : 0 < Δ) (a : ℝ) :
    (gaussianReal 0 Δ.toNNReal).map (fun x => x + a) =
      (gaussianReal 0 Δ.toNNReal).withDensity
        (fun x => ENNReal.ofReal (Real.exp ((a*x - a^2/2)/Δ))) := by
  have hv : Δ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hΔ).ne'
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero _ hv, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  ext1 x
  rw [Pi.mul_apply,gaussianPDF,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal,gaussianPDFReal,Real.coe_toNNReal _ hΔ.le,mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
  congr 2
  field_simp
  ring

theorem step_shift (hΔ : 0 < Δ) (v : State ι) :
    (step ι Δ).map (fun x => x + v) =
      (step ι Δ).withDensity (fun x =>
        ENNReal.ofReal (Real.exp (∑ i, (v i*x i - v i^2/2)/Δ))) :=
  pi_shift (gaussianReal 0 Δ.toNNReal) (fun i x => x + v i)
    (fun i x => (v i*x - v i^2/2)/Δ) (by fun_prop) (by fun_prop)
    (fun i => single_shift hΔ (v i))

theorem map_add (hΔ : 0 < Δ) (v : Sample m ι) (r : ℝ) :
    (law m ι Δ).map (fun W => W + r • v) =
      (law m ι Δ).withDensity (fun W => ENNReal.ofReal (Real.exp (exponent Δ v r W))) := by
  have hh := pi_shift (step ι Δ) (fun j x => x + (r • v) j)
    (fun j x => ∑ i, ((r • v) j i*x i - (r • v) j i^2/2)/Δ)
    (by fun_prop) (by fun_prop) (fun j => step_shift hΔ ((r • v) j))
  refine hh.trans ?_
  unfold law
  congr 1
  ext1 W
  congr 2
  simp only [Pi.smul_apply,smul_eq_mul,exponent,pairing,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation
end
