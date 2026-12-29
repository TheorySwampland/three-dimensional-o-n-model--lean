module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Block
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The mean of a full fine block scales by its volume. The
conditional prediction preserves the mean and therefore also
preserves the centered subspace after translation and summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)
    (hh : Homogeneous q)

open StatisticalMechanics LocalTest
open Reading.Orbit renaming weight → stageWeight

def average : regular hk →ₗ[ℝ] ℝ :=
  (source hk).law.toLinearMap.comp (regular hk).subtype

theorem law_integral (f : Hilbert q) :
    (source hk).law f = ∫ x, f x ∂q.toMeasure := by
  simpa only [Measure.restrict_univ] using!
    L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top q.toMeasure _) f

theorem translate_mean (u : Site) (f : Hilbert q) :
    (source hk).law (translate hh u f) = (source hk).law f := by
  rw [law_integral,law_integral]
  refine (integral_congr_ae (translate_ae hh u f)).trans ?_
  have hm := shift_preserves hh u
  have hf : AEStronglyMeasurable (⇑f) (q.toMeasure.map (Reference.shift u)) := by
    rw [hm.map_eq]
    exact (Lp.memLp f).aestronglyMeasurable
  exact (integral_map hm.measurable.aemeasurable hf).symm.trans (by rw [hm.map_eq])

theorem shift_mean (u : Site) (h : regular hk) :
    average hk (shiftMap hk hh u h) = average hk h :=
  translate_mean hk hh u h.val

theorem flux_mean (u : Site) (h : regular hk) :
    average hk (shiftMap hk hh u h - h) = 0 := by
  rw [map_sub,shift_mean,sub_self]

theorem block_mean (h : regular hk) :
    average hk (block hk hh h) = (width m:ℝ)^3 * average hk h := by
  simp only [block,LinearMap.sum_apply,map_sum,shift_mean,sum_const,nsmul_eq_mul,
    PhaseDiagram.Pressure.box_card,Nat.cast_pow]
  rfl

omit [Nonempty A] in
theorem translate_one (u : Site) :
    translate hh u (Hilbert.tests q).one = (Hilbert.tests q).one := by
  have hc : ⇑(Hilbert.tests q).one =ᵐ[q.toMeasure] (fun _ => (1:ℝ)) := by
    simpa only [Set.indicator_univ] using!
      @indicatorConstLp_coeFn _ _ _ 2 q.toMeasure _ _
        MeasurableSet.univ (measure_ne_top _ _) (1:ℝ)
  apply Lp.ext
  exact (translate_ae hh u _).trans
    (((shift_preserves hh u).quasiMeasurePreserving.ae_eq_comp hc).trans hc.symm)

variable {hk} (e : Estimates hk)

def unitTest : regular hk := ⟨_,regular_one e⟩

theorem average_unit : average hk (unitTest e) = 1 := (source hk).law_one

theorem shift_unit (u : Site) : shiftMap hk hh u (unitTest e) = unitTest e :=
  Subtype.ext (translate_one hh u)

theorem block_unit : block hk hh (unitTest e) = (box m).card • unitTest e := by
  simp only [block,LinearMap.sum_apply,shift_unit,sum_const]

theorem advance_unit : advance hh e (unitTest e) = (box m).card • unitTest e := by
  have he : LocalTest.reverse e (unitTest e) = unitTest e := Subtype.ext (constant hk)
  rw [advance,LinearMap.comp_apply,block_unit,map_nsmul,he]

theorem advance_mean (h : regular hk) :
    average hk (advance hh e h) = (width m:ℝ)^3 * average hk h :=
  (Orbit.mean hk (block hk hh h).val).trans (block_mean hk hh h)

theorem advance_centered {h : regular hk} (hm : average hk h = 0) :
    average hk (advance hh e h) = 0 := by
  rw [advance_mean,hm,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
