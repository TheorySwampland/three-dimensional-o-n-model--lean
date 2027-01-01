module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Sine

/-! Pick the finite templates on the positive side. The opposite
cells are read in the reflected frame, with the same inverse matrix. -/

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


structure Template (s : Resolution) (I : Type) [Fintype I] [DecidableEq I] (Q : FieldLaw 2) where
  ε : ℝ
  pos : 0 < ε
  B : ℝ
  nonneg : 0 ≤ B
  preserves : MeasurePreserving mirrorField Q.toMeasure Q.toMeasure
  outer : ∀ m, Fin (s.count m) → I → List (SpinTest 2)
  inner : ∀ m, Fin (s.count m) → I → List (SpinTest 2)
  same : ∀ m i j, outer m (s.pair m i) j = (outer m i j).map mirrorTest
  turns : ∀ m i j, inner m (s.pair m i) j = (inner m i j).map mirrorTest
  support : ∀ m i, i ∈ s.side m → ∀ a, ∀ f ∈ inner m i a,
    HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ s.cap m i
  price : ∀ m i, i ∈ s.side m →
    matrix Q (outer m i) (inner m i) ε ∈ Observation.region ε B (inner m i)

namespace Template

variable (d : Template s I Q)

theorem good (m : ℕ) (i : Fin (s.count m)) :
    matrix Q (d.outer m i) (d.inner m i) d.ε ∈ Observation.region d.ε d.B (d.inner m i) := by
  by_cases hi : i ∈ s.side m
  · exact d.price m i hi
  have hh := d.price m (s.pair m i) ((s.transport m i).mpr hi)
  rw [funext (d.same m i),funext (d.turns m i),reflect_matrix d.preserves] at hh
  simpa only [Observation.region,expense,List.length_map] using hh

def grid (m : ℕ) := Observation.grid d.pos (d.good m)

theorem moves (m : ℕ) (i : Fin (s.count m)) (a : I) (ω : Field 2) :
    (d.grid m).read i a (mirrorField ω) = (d.grid m).read (s.pair m i) a ω := by
  change dual Q (d.outer m i) (d.inner m i) d.ε a (mirrorField ω) =
    dual Q (d.outer m (s.pair m i)) (d.inner m (s.pair m i)) d.ε a ω
  rw [funext (d.same m i),funext (d.turns m i),reflect_dual d.preserves]

theorem near (m : ℕ) (i : Fin (s.count m)) (hi : i ∈ s.side m) (a : I) :
    Measurable[info (s.cap m i)] ((d.grid m).read i a) := by
  let : MeasurableSpace (Field 2) := info (s.cap m i)
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul
    (local_word d.ε (d.inner m i j) (d.support m i hi j))

set_option maxHeartbeats 600000 in
theorem localize (m : ℕ) (i : Fin (s.count m)) (a : I) :
    Measurable[info (s.cap m i)] ((d.grid m).read i a) := by
  by_cases hi : i ∈ s.side m
  · exact d.near m i hi a
  have hs : ∀ x ∈ s.cap m (s.pair m i), Collision.Mirror.point (1/2) x ∈ s.cap m i := by
    intro x hx
    simpa only [s.square m i] using cap_mirror s m (s.pair m i) hx
  have hm := (d.near m _ ((s.transport m i).mpr hi) a).comp (mirror_info hs)
  have he : (d.grid m).read (s.pair m i) a ∘ mirrorField = (d.grid m).read i a := by
    funext ω
    rw [Function.comp_apply,d.moves,s.square m]
  rw [← he]
  exact hm

def instrument : Instrument s I where
  B := d.B
  nonneg := d.nonneg
  grid := d.grid
  uniform _ := rfl
  localize := d.localize
  moves := d.moves

theorem project (h : IntegrableWords Q) (m : ℕ) (i : Fin (s.count m)) (j : I) (c : I → ℝ) :
    (∫ ω, word 0 (d.outer m i j) ω * (d.grid m).apply i ((d.grid m).sample ω) c
      ∂Q.toMeasure) = c j :=
  Observation.project d.pos (d.good m) h i j c

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
