module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Crown

/-! Joint measurability when both radii, the tube length and the
angle on the moving cap vary. The strict entry convention in the
lattice score is retained throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {Ω : Type*} [MeasurableSpace Ω] {d r u v : Ω → ℝ}
    {a : Ω → Circle} {z : Ω → ℂ}

theorem aperture_graph (hd : Measurable d) (hr : Measurable r) (hu : Measurable u) :
    Measurable (fun x => aperture (d x) (r x) (u x)) := by
  apply continuous_arccos.measurable.comp
  unfold cutCos
  fun_prop

theorem clock_graph (hd : Measurable d) (hr : Measurable r) (hz : Measurable z) :
    Measurable (fun x => clock (d x) (r x) (z x)) :=
  (Complex.measurable_arg.comp hz).sub (aperture_graph hd hr hz.norm)

theorem site_graph (hd : Measurable d) (hr : Measurable r) (ha : Measurable a)
    (hz : Measurable z) : Measurable (fun x => observed (d x) (r x) false (a x) (z x)) := by
  apply measurable_finset_iff.mpr
  intro i
  by_cases hi : i = 0
  · simp only [mem_observed,hi,ne_eq,not_true_eq_false,false_and]
    exact measurable_const
  have hw : Measurable (fun x => z x + rotation (a x) (embed i)) :=
    hz.add ((Circle.measurable_coe.comp ha).mul_const _)
  simp only [mem_observed,past,mem_ofPred_eq,radial,mem_Ioo,ne_eq,hi,not_false_eq_true,
    true_and,Bool.false_eq_true,ite_false]
  apply measurableSet_setOfPred.mp
  simp only [ofPred_and]
  exact ((measurableSet_lt (hd.sub hr) hw.norm).inter
    (measurableSet_lt hw.norm (hd.add hr))).inter
    ((measurableSet_lt (aperture_graph hd hr hw.norm).neg (Complex.measurable_arg.comp hw)).inter
      (measurableSet_lt (clock_graph hd hr hw) (clock_graph hd hr hz)))

theorem point_graph (hd : Measurable d) (hr : Measurable r) (hu : Measurable u)
    (hv : Measurable v) :
    Measurable (fun x => tracePoint (d x) (r x) (u x) (capRadius (d x) (r x) (π-v x))) := by
  have h : Measurable (fun x => capRadius (d x) (r x) (π-v x)) := by
    unfold capRadius
    fun_prop
  exact (Complex.continuous_ofReal.measurable.comp h).mul (Circle.measurable_coe.comp
    (Circle.exp.continuous.measurable.comp (hu.add (aperture_graph hd hr h))))

theorem angular_graph (S : Finset Sweep.Site → ℝ) (hd : Measurable d) (hr : Measurable r)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => angular S (d x) (r x) (u x) (v x)) := by
  let p (x : Ω) := tracePoint (d x) (r x) (u x) (capRadius (d x) (r x) (π-v x))
  have hz : Measurable p := point_graph hd hr hu hv
  have hm : Measurable (fun q : Ω × Circle => score S (d q.1) (r q.1) false q.2 (p q.1)) :=
    (measurable_of_countable (increment S 0)).comp (site_graph (hd.comp measurable_fst)
      (hr.comp measurable_fst) measurable_snd (hz.comp measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
