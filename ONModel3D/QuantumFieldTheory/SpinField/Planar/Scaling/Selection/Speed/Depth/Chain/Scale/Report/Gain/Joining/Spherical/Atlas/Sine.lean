module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Instrument
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Mirror

/-! Finite products of sines are local observables, and simultaneous
reflection of the testing and input words preserves their matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open scoped RealInnerProductSpace Topology Classical

open MeasureTheory Reference.Observation
open Letter.Packet.Field.Plane (above mirrorField mirrorTest mirror_apply mirror_twice)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open NonGaussian.Pairing (IntegrableWords)
variable {s : Resolution} {I : Type} [Fintype I] {Q : FieldLaw 2}
variable [DecidableEq I]
open Reference
open Letter.Packet.Field.Plane (mirror_test_apply mirror_info)


theorem local_word {U : Set (Point 2)} (ε : ℝ) (L : List (SpinTest 2))
    (h : ∀ f ∈ L, HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ U) :
    Measurable[info U] (word ε L) := by
  let : MeasurableSpace (Field 2) := info U
  induction L with
  | nil => exact measurable_const
  | cons f L ih =>
    obtain ⟨hc,hs⟩ := h f List.mem_cons_self
    have hm := evaluate hc hs
    exact (hm.mul (Real.continuous_sinc.measurable.comp (measurable_const.mul hm))).mul
      (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem reflect_word (ε : ℝ) (L : List (SpinTest 2)) (ω : Field 2) :
    word ε (L.map mirrorTest) ω = word ε L (mirrorField ω) := by
  simp only [word,List.map_map,Function.comp_def,mirror_apply]

omit [Fintype I] [DecidableEq I] in
theorem reflect_matrix (h : MeasurePreserving mirrorField Q.toMeasure Q.toMeasure)
    (u v : I → List (SpinTest 2)) (ε : ℝ) :
    matrix Q (fun i => (u i).map mirrorTest) (fun i => (v i).map mirrorTest) ε =
      matrix Q u v ε := by
  ext i j
  simp only [matrix,moment,reflect_word]
  have ht := integral_map h.measurable.aemeasurable
    (((continuous_word 0 (u i)).mul (continuous_word ε (v j))).measurable.aestronglyMeasurable
      (μ := Q.toMeasure.map mirrorField))
  rw [h.map_eq] at ht
  exact ht.symm

theorem reflect_dual (h : MeasurePreserving mirrorField Q.toMeasure Q.toMeasure)
    (u v : I → List (SpinTest 2)) (ε : ℝ) (a : I) (ω : Field 2) :
    dual Q (fun i => (u i).map mirrorTest) (fun i => (v i).map mirrorTest) ε a ω =
      dual Q u v ε a (mirrorField ω) := by
  simp only [dual,reflect_matrix h,reflect_word]

theorem cap_mirror (s : Resolution) (m : ℕ) (i : Fin (s.count m)) {x : Point 2}
    (hx : x ∈ s.cap m i) : Collision.Mirror.point (1/2) x ∈ s.cap m (s.pair m i) := by
  change dist (embed _) _ < _
  rw [embed_reflect,s.center_pair,flip_dist]
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
