module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Stein

/-!
# Differentiating signal moments in the report and along the precision path
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

namespace Experiment

variable (P : Experiment Ω I) {U : Ω → ℝ}

open Matrix
open StatisticalMechanics.PhaseDiagram.Infrared (hasDerivAt_integral_compact)

theorem joint_weight (z : Table I) :
    Continuous (fun p : ℝ × Ω => P.weight p.1 z p.2) :=
  Gaussian.likelihood_continuous.comp (P.joint.prodMk continuous_const)

variable [DecidableEq I]

theorem axis_weight (i : I) (t : ℝ) (ω : Ω) (z : Table I) (s : ℝ) :
    HasDerivAt (fun u : ℝ => P.weight t (z+u • axis i) ω)
      (amplitude P.selector t i * P.column i ω * P.weight t (z+s • axis i) ω) s := by
  unfold weight Gaussian.likelihood
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,axis,dotProduct_single_one]
  have h := ((hasDerivAt_id' s).mul_const (P.drive t ω i)).const_add (P.drive t ω ⬝ᵥ z)
  convert (h.sub_const (P.drive t ω ⬝ᵥ P.drive t ω / 2)).exp using 1
  simp only [drive]
  ring

theorem axis_read (hU : Continuous U) (i : I) (t : ℝ) (z : Table I) (s : ℝ) :
    HasDerivAt (fun u : ℝ => P.read U t (z+u • axis i))
      (amplitude P.selector t i * P.read (P.attach U i) t (z+s • axis i)) s := by
  let f (u : ℝ) (ω : Ω) := U ω * P.weight t (z+u • axis i) ω
  let g (u : ℝ) (ω : Ω) :=
    amplitude P.selector t i * (P.attach U i ω * P.weight t (z+u • axis i) ω)
  have hf (u : ℝ) : Continuous (f u) := hU.mul (P.continuous_weight t _)
  have hg : Continuous (Function.uncurry g) := by
    have hv : Continuous (fun p : ℝ × Ω => z + p.1 • axis i) :=
      continuous_const.add (continuous_fst.smul continuous_const)
    exact continuous_const.mul (((P.continuous_attach hU i).comp continuous_snd).mul
      (Gaussian.likelihood_continuous.comp
        (((P.continuous_drive t).comp continuous_snd).prodMk hv)))
  have hd (u : ℝ) (ω : Ω) : HasDerivAt (fun w => f w ω) (g u ω) u := by
    convert (P.axis_weight i t ω z u).const_mul (U ω) using 1
    unfold g attach
    ring
  have hh := hasDerivAt_integral_compact (μ := P.prior.toMeasure) f g hf hg hd s
  simpa only [read,f,g,integral_const_mul] using hh

omit [DecidableEq I] in
theorem coordinate_derivative (z : Table I) (ω : Ω) (i : I) (t : ℝ) :
    HasDerivAt (fun u => P.drive u ω i * z i - (P.drive u ω i)^2/2)
      (velocity P.selector t i *
        (P.column i ω * z i - amplitude P.selector t i * (P.column i ω)^2)) t := by
  have hd := (amplitude_deriv P.selector i t).mul_const (P.column i ω)
  refine ((hd.mul_const (z i)).fun_sub ((hd.fun_pow 2).div_const 2)).congr_deriv ?_
  ring

omit [DecidableEq I] in
theorem weight_derivative (z : Table I) (ω : Ω) (t : ℝ) :
    HasDerivAt (fun u => P.weight u z ω)
      (P.weight t z ω * ∑ i, velocity P.selector t i *
        (P.column i ω * z i - amplitude P.selector t i * (P.column i ω)^2)) t := by
  let f (i : I) (u : ℝ) := P.drive u ω i * z i - (P.drive u ω i)^2/2
  let g (i : I) := velocity P.selector t i *
    (P.column i ω * z i - amplitude P.selector t i * (P.column i ω)^2)
  have hd (i : I) (_ : i ∈ Finset.univ) : HasDerivAt (f i) (g i) t :=
    P.coordinate_derivative z ω i t
  have he (u) : P.weight u z ω = Real.exp (∑ i, f i u) := by
    simp only [f,weight,likelihood,dotProduct,Finset.sum_div,Finset.sum_sub_distrib,sq]
  simp_rw [he]
  exact (HasDerivAt.fun_sum hd).exp

def drift (U : Ω → ℝ) (i : I) (t : ℝ) (z : Table I) :=
  z i * P.read (P.attach U i) t z -
    amplitude P.selector t i * P.read (P.attach (P.attach U i) i) t z

omit [DecidableEq I] in
theorem read_derivative (hU : Continuous U) (z : Table I) (t : ℝ) :
    HasDerivAt (fun u => P.read U u z)
      (∑ i, velocity P.selector t i * P.drift U i t z) t := by
  let f (u : ℝ) (ω : Ω) := U ω * P.weight u z ω
  let g (i : I) (u : ℝ) (ω : Ω) := velocity P.selector u i *
    (z i * (P.attach U i ω * P.weight u z ω) -
      amplitude P.selector u i * (P.attach (P.attach U i) i ω * P.weight u z ω))
  let G (u : ℝ) (ω : Ω) := ∑ i, g i u ω
  have hf (u : ℝ) : Continuous (f u) := hU.mul (P.continuous_weight u z)
  have hg (i : I) : Continuous (Function.uncurry (g i)) := by
    have hu := P.continuous_attach hU i
    have hv := P.continuous_attach hu i
    exact ((continuous_velocity P.selector i).comp continuous_fst).mul
      ((continuous_const.mul ((hu.comp continuous_snd).mul (P.joint_weight z))).sub
      (((continuous_amplitude P.selector i).comp continuous_fst).mul
        ((hv.comp continuous_snd).mul (P.joint_weight z))))
  have hG : Continuous (Function.uncurry G) :=
    continuous_finsetSum _ fun i _ => hg i
  have hd (u : ℝ) (ω : Ω) : HasDerivAt (fun w => f w ω) (G u ω) u := by
    convert (P.weight_derivative z ω u).const_mul (U ω) using 1
    unfold G
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold g attach
    ring
  have hv := hasDerivAt_integral_compact (μ := P.prior.toMeasure) f G hf hG hd t
  have hg' (i : I) (_ : i ∈ Finset.univ) : Integrable (g i t) P.prior.toMeasure :=
    ((hg i).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he : (∫ ω, G t ω ∂P.prior.toMeasure) =
      ∑ i, velocity P.selector t i * P.drift U i t z := by
    unfold G
    rw [integral_finsetSum _ hg']
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc := P.continuous_attach hU i
    have hi := P.read_integrable hc t z
    have hj := P.read_integrable (P.continuous_attach hc i) t z
    unfold g drift read
    rw [integral_const_mul, integral_sub (hi.const_mul _) (hj.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [he] at hv
  exact hv

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
