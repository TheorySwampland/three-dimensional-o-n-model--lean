module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.Tactic.Abel

/-! The complex observables for a fixed leg and for a double insertion
with a finite magnetic window. The window is not normalized here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

def single (x : Site) (σ : SpinConfiguration 2) : ℂ := XY.point (σ x)

def dressed (x : Site) (D : Finset Site) (σ : SpinConfiguration 2) : ℂ :=
  ∑ u ∈ D, ((XY.point (σ x) ^ 2 / XY.point (σ u) : Circle) : ℂ)

theorem continuous_single (x : Site) : Continuous (single x) :=
  continuous_subtypeVal.comp (XY.point.continuous.comp (continuous_apply x))

theorem single_local (x : Site) (σ τ : SpinConfiguration 2) (h : Set.EqOn σ τ {x}) :
    single x σ = single x τ := by rw [single, single, h (Set.mem_singleton x)]

theorem continuous_dressed (x : Site) (D : Finset Site) : Continuous (dressed x D) := by
  apply continuous_finsetSum
  intro u _
  exact continuous_subtypeVal.comp (((XY.point.continuous.comp (continuous_apply x)).pow 2).div'
    (XY.point.continuous.comp (continuous_apply u)))

theorem dressed_local (x : Site) (D : Finset Site) (σ τ : SpinConfiguration 2)
    (h : Set.EqOn σ τ (↑(insert x D : Finset Site) : Set Site)) :
    dressed x D σ = dressed x D τ := by
  unfold dressed
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [h (Finset.mem_insert_self _ _), h (Finset.mem_insert_of_mem hu)]

theorem pair_single (hν : IsFreeBoundaryState β ν) (x y : Site) :
    realPair ν (single x) (single y) = twoPoint ν (x-y) := by
  rw [← corr_dipole hν]
  apply integral_congr_ae
  filter_upwards with σ
  change ((XY.point (σ x) : ℂ) * conj (XY.point (σ y) : ℂ)).re =
    XY.re (XY.point (σ x) / XY.point (σ y))
  simp only [XY.re, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem pair_window (ν : ProbabilityMeasure (SpinConfiguration 2)) (x y : Site)
    (D : Finset Site) :
    realPair ν (dressed x D) (single y) = ∑ u ∈ D, Bridge.fourPoint ν x x y u := by
  let f (u : Site) (σ : SpinConfiguration 2) :=
    XY.re (XY.point (σ x) * XY.point (σ x) / (XY.point (σ y) * XY.point (σ u)))
  have hi (u : Site) : Integrable (f u) ν.toMeasure := by
    have hc : Continuous (f u) := by unfold f; apply XY.continuous_re.comp; fun_prop
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold Bridge.fourPoint
  rw [← integral_finsetSum D (fun u _ => hi u)]
  apply integral_congr_ae
  filter_upwards with σ
  rw [dressed, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [single, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
  change XY.re _ = XY.re _
  congr 1
  simp only [sq, div_eq_mul_inv, mul_inv]
  rw [mul_assoc, mul_comm (XY.point (σ u))⁻¹]

theorem pair_dressed (ν : ProbabilityMeasure (SpinConfiguration 2)) (x y : Site)
    (D E : Finset Site) (T : Site → Site) :
    realPair ν (dressed x D) (fun σ => dressed y E (σ ∘ T)) =
      ∑ u ∈ D, ∑ v ∈ E, mixed ν x (T y) (T v) u := by
  let f (u v : Site) (σ : SpinConfiguration 2) :=
    XY.re (XY.point (σ x) ^ 2 / XY.point (σ (T y)) ^ 2 * (XY.point (σ (T v)) / XY.point (σ u)))
  have hi (u v : Site) : Integrable (f u v) ν.toMeasure := by
    have hc : Continuous (f u v) := by unfold f; apply XY.continuous_re.comp; fun_prop
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  change _ = ∑ u ∈ D, ∑ v ∈ E, ∫ σ, f u v σ ∂ν.toMeasure
  simp_rw [← integral_finsetSum E (fun v _ => hi _ v)]
  rw [← integral_finsetSum D (fun u _ => integrable_finsetSum E fun v _ => hi u v)]
  apply integral_congr_ae
  filter_upwards with σ
  rw [dressed, dressed, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum, Function.comp_apply, f]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
  change XY.re _ = XY.re _
  congr 1
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul, ofMul_inv]
  abel

theorem mirror_dressed (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin 3)
    (k : ℤ) (x : Site) (D : Finset Site) :
    mirrorPair ν i k (dressed x D) =
      ∑ u ∈ D, ∑ v ∈ D, mixed ν x ((Normal.axis i).mirror k x)
        ((Normal.axis i).mirror k v) u :=
  pair_dressed ν x x D D _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection
end
