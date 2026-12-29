module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Distinct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Equivariance

/-! The adjoint reading can be expanded on any window containing both
the channel support and the translated test. Each input atom evaluates
the test exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap

open Reference MeasureTheory Meet.Reading
open UniqueCFT.Report (Law)
open Finset
open scoped Classical


open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet Stress Critical StatisticalMechanics

variable {A : Type} [Fintype A] {r n : ℕ} {J : Channel (width r) A}

open scoped RealInnerProductSpace
open Meet.Restart.Layer (translate)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {μ : FieldLaw 2} {W : Reader A} {q : Letters A} {Δ a : ℝ}

theorem input_atom (hk : J.push q = q) (hh : Homogeneous q) (i : Site)
    (f : (↥(box n) → A) → ℝ) {T : Finset Site}
    (ht : region J n i ⊆ T) (y : ↥T → A) :
    (∫ z in event T y, translate hh i ((Hilbert.tests q).expand (box n) f) z ∂q.toMeasure) =
      entries q T y * f (Reading.project ht y ∘ slot J n i) := by
  have hi : move i (box n) ⊆ T := subset_union_left.trans ht
  rw [Terminal.integral_average hk,Restart.Layer.translate_expand hh]
  exact congrArg (entries q T y * ·) ((Orbit.source hk).average_expand hi
    (fun z => f (z ∘ moveIndex i (box n))) y)

omit [Nonempty A] in
theorem atom_integral (hμ : ConformalLaw μ Δ) (hw : Realizes μ Δ J q W a)
    (T : Finset Site) (y : ↥T → A) :
    entries q T y = ∫ ω, probability W T y (Sensor.D Δ r ω) ∂μ.toMeasure := by
  rw [← hw.draw,Sensor.draw_entries]
  have hd := Sensor.preserving hμ r
  conv_lhs => rw [← hd.map_eq]
  exact (integral_map hd.measurable.aemeasurable
    ((Push.measurable_probability W T y).aestronglyMeasurable.mono_measure
      (le_of_eq hd.map_eq)))

theorem observed (hk : J.push q = q) (hh : Homogeneous q)
    (hμ : ConformalLaw μ Δ) (hw : Realizes μ Δ J q W a) (S : Finset Site) (x : ↥S → A)
    (i : Site) (f : (↥(box n) → A) → ℝ) {T : Finset Site}
    (ht : region J n i ⊆ T) (hs : J.support S ⊆ T) :
    ⟪(Hilbert.tests q).word S x, Orbit.step hk
      (translate hh i ((Hilbert.tests q).expand (box n) f))⟫ =
    ∫ ω, ∑ y : ↥T → A, probability W T y (Sensor.D Δ r ω) *
      (f (Reading.project ht y ∘ slot J n i) *
        (J.block S (Reading.project hs y)).mass x) ∂μ.toMeasure := by
  refine (L2.inner_indicatorConstLp_one (measurable_event S x)
    (measure_ne_top _ _) _).trans ?_
  rw [Meet.Terminal.column hk S x _ hs]
  have hi (y : ↥T → A) : Integrable (fun ω => probability W T y (Sensor.D Δ r ω)) μ.toMeasure := by
    refine (integrable_const (1:ℝ)).mono' ((Push.measurable_probability W T y).comp
      (Sensor.preserving hμ r).measurable).aestronglyMeasurable ?_
    exact .of_forall fun _ => (Real.norm_eq_abs _).trans_le (Push.probability_abs ..)
  rw [integral_finsetSum _ fun y _ => (hi y).mul_const _]
  refine sum_congr rfl fun y _ => ?_
  rw [input_atom hk hh i f ht,atom_integral hμ hw,integral_mul_const,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap
end
