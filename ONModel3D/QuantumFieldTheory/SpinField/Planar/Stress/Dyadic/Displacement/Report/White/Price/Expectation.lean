module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Integrability

/-!
# Gaussian differentiation along the alternating-band path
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

def value (d : ℝ) (U : Ω → ℝ) (t : ℝ) :=
  ∫ z, P.square d U t z ∂law I

theorem vary (d : ℝ) (hU : Continuous U) (z : Table I) (t : ℝ) :
    HasDerivAt (fun s => P.square d U s z) (P.variation d U t z) t := by
  have hp := P.read_derivative (U := 1) continuous_const z t
  have hu := P.read_derivative hU z t
  have h := current_derivative hp hu (P.mass_pos t z) d
  rw [current_sum] at h
  refine h.congr_deriv ?_
  unfold variation
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold term first second mass drift
  rw [P.one_attach,current_linear]

theorem varied (d : ℝ) (hU : Continuous U) (t : ℝ) :
    HasDerivAt (P.value d U) (∫ z, P.variation d U t z ∂law I) t :=
  (P.square_tame isCompact_Icc d hU).derivative (P.variation_tame isCompact_Icc d hU)
    (Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_one _))
    (fun _ _ z => P.vary d hU z _)

variable [DecidableEq I]

theorem first_axis (d : ℝ) (hU : Continuous U) (i : I) (t : ℝ)
    (z : Table I) (s : ℝ) :
    HasDerivAt (fun u : ℝ => P.first d U i t (z+u • axis i))
      (amplitude P.selector t i * (P.second d U i t (z+s • axis i) +
        2 * P.contribution d U i t (z+s • axis i))) s := by
  have hp := P.axis_read (U := 1) continuous_const i t z s
  rw [P.one_attach] at hp
  exact current_axis hp (P.axis_read hU i t z s)
    (P.axis_read (P.continuous_column i) i t z s)
    (P.axis_read (P.continuous_attach hU i) i t z s) (P.mass_pos t _) d

theorem integral_term (d : ℝ) (hU : Continuous U) (i : I) (t : ℝ) :
    (∫ z, P.term d U i t z ∂law I) =
      speed t * sign P.selector i * ∫ z, P.contribution d U i t z ∂law I := by
  let K := Set.Icc (t-1) (t+1)
  have hK : IsCompact K := isCompact_Icc
  have ht : t ∈ K := ⟨by linarith,by linarith⟩
  have hf := P.first_tame hK d hU i
  have hg := P.second_tame hK d hU i
  have hh := P.contribution_tame hK d hU i
  have ha := P.amplitude_tame hK i
  have hv := ha.mul (hg.add ((Tame.const K 2).mul hh))
  have h := stein hf hv ht i (P.first_axis d hU i t)
  have hi := ((Tame.coord K i).mul hf).integrable ht
  have hj := (ha.mul hg).integrable ht
  have hk := ((Tame.const K 2).mul hh).integrable ht
  unfold term
  rw [integral_const_mul,integral_sub hi hj,h,integral_const_mul,
    integral_add (hg.integrable ht) hk,integral_const_mul,integral_const_mul,
    ← rate P.selector i t]
  ring

theorem derivative (d : ℝ) (hU : Continuous U) (t : ℝ) :
    HasDerivAt (P.value d U)
      (speed t * ∑ i, sign P.selector i * ∫ z, P.contribution d U i t z ∂law I) t := by
  refine (P.varied d hU t).congr_deriv ?_
  have hi (i : I) (_ : i ∈ Finset.univ) : Integrable (P.term d U i t) (law I) :=
    (P.term_tame (K := {t}) isCompact_singleton d hU i).integrable (Set.mem_singleton _)
  unfold variation
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (P.integral_term d hU i t).trans (mul_assoc _ _ _)

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
