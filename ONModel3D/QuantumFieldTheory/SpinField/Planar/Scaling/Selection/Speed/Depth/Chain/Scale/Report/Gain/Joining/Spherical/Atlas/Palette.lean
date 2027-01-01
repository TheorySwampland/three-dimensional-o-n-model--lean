module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Template

/-! Complete each positive template by reflection without making
a second rank or normalization choice. -/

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


def complete (s : Resolution) (U : ∀ m, Fin (s.count m) → I → List (SpinTest 2))
    (m : ℕ) (i : Fin (s.count m)) (j : I) :=
  if i ∈ s.side m then U m i j else (U m (s.pair m i) j).map mirrorTest

omit [Fintype I] [DecidableEq I] in
theorem complete_side (U : ∀ m, Fin (s.count m) → I → List (SpinTest 2))
    {m : ℕ} {i : Fin (s.count m)} (hi : i ∈ s.side m) :
    complete s U m i = U m i := funext fun _ => ite_eq_left hi

omit [Fintype I] [DecidableEq I] in
theorem complete_turn (U : ∀ m, Fin (s.count m) → I → List (SpinTest 2))
    (m : ℕ) (i : Fin (s.count m)) (j : I) :
    complete s U m (s.pair m i) j = (complete s U m i j).map mirrorTest := by
  have he : mirrorTest ∘ mirrorTest = id := by
    funext f
    apply SchwartzMap.ext
    intro x
    rw [Function.comp_apply,mirror_test_apply,mirror_test_apply,
      Collision.Mirror.point_involutive]
    rfl
  by_cases hi : i ∈ s.side m <;> simp [complete,hi,s.transport,s.square m i,List.map_map,he]

def palette (s : Resolution) (hQ : MeasurePreserving mirrorField Q.toMeasure Q.toMeasure)
    (U V : ∀ m, Fin (s.count m) → I → List (SpinTest 2))
    (hv : ∀ m i, i ∈ s.side m → ∀ a, ∀ f ∈ V m i a,
      HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ s.cap m i)
    {ε B : ℝ} (he : 0 < ε) (hb : 0 ≤ B)
    (hp : ∀ m i, i ∈ s.side m → matrix Q (U m i) (V m i) ε ∈ Observation.region ε B (V m i)) :
    Template s I Q where
  ε := ε
  pos := he
  B := B
  nonneg := hb
  preserves := hQ
  outer := complete s U
  inner := complete s V
  same := complete_turn U
  turns := complete_turn V
  support m i hi := by rw [complete_side V hi]; exact hv m i hi
  price m i hi := by rw [complete_side V hi,complete_side U hi]; exact hp m i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
