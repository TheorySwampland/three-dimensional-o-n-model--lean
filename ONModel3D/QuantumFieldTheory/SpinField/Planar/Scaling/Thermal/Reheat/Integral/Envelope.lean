module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Integral.Envelope

/-! Integrate an inverse-square singularity on each contracted pair.
The two legs need not live in disjoint windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral

open MeasureTheory Set
open QFTInfra.Foundation (Point Config)

def edge (C : ℝ) (u : Point 2 × Point 2) : ℝ :=
  C * (1 + ‖u.1 - u.2‖ ^ (-(2:ℝ)))

theorem measurable_edge (C : ℝ) : Measurable (edge C) := by unfold edge; fun_prop

theorem integrable_edge {K : Set (Point 2)} (hK : IsCompact K) (C : ℝ) :
    Integrable (edge C) ((volume.restrict K).prod (volume.restrict K)) := by
  let f := K.indicator (fun _ => (1:ℝ))
  have hf : Integrable f := (integrable_indicator_iff hK.measurableSet).mpr
    (integrableOn_const hK.measure_lt_top.ne)
  have hm : Measurable f := measurable_const.indicator hK.measurableSet
  have hb (y) : ‖f y‖ ≤ 1 := by
    by_cases hy : y ∈ K <;> simp [f,hy]
  have hi := (Collision.integrable_envelope_of (p := 2) (by norm_num) (by norm_num)
    hf hf hm hm hb).const_mul C
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  refine hi.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (hK.measurableSet.prod hK.measurableSet)] with u hu
  simp only [edge,f,indicator_of_mem hu.1,indicator_of_mem hu.2,mul_one]

def box (K : Set (Point 2)) (n : ℕ) := Set.univ.pi (fun _ : Fin n => K)

theorem envelope {K : Set (Point 2)} (hK : IsCompact K) (hp : 0 < volume K)
    (n : ℕ) (C : ℝ) :
    Integrable ((box K n).indicator (pairs (edge C) Finset.univ)) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have : NeZero (volume.restrict K) := by simp [neZero_iff,Measure.restrict_eq_zero,hp.ne']
  apply (integrable_indicator_iff (MeasurableSet.univ_pi fun _ => hK.measurableSet)).mpr
  rw [IntegrableOn,volume_pi,Measure.restrict_pi_pi]
  exact finite (measurable_edge C) (integrable_edge hK C) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral
