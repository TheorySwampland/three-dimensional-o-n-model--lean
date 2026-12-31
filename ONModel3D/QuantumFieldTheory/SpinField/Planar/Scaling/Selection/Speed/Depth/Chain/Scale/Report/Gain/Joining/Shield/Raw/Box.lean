module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Probe

/-! After the wall is included, replace the local input by an
independent draw with that same wall. All previous evidence may
remain in force if it only reads the known prefix on this box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Frontier (Ordered)
open scoped Classical ENNReal

variable {Λ S : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {R : Finset I} {K : Ordered I A (Pattern 2 Λ)}
    {D F : Evidence (∀ i, A i)} {x y u v : Draw Λ (∀ i, A i)}

namespace Exchange


variable {J : Evidence (∀ i, A i)} {V : Probe Λ (∀ i, A i)}
    {w : Weight Λ (∀ i, A i)} {f g : Draw Λ (∀ i, A i) → ℝ≥0∞}

def Within (D : Evidence (∀ i, A i)) (S : Finset Site) (R : Finset I) :=
  ∀ u v : Draw Λ (∀ i, A i), D.same v (splice S R u v)

structure Access (D J : Evidence (∀ i, A i)) (S : Finset Site) (R : Finset I) : Prop where
  pins : ∀ i : ↥Λ, i.val ∈ S → i.val ∈ D.pins → i.val ∈ J.pins
  code : ∀ u v : Draw Λ (∀ i, A i), J.same u v → D.code u.2 (patch R u.2 v.2)

structure Box (V : Probe Λ (∀ i, A i)) (S : Finset Site) (R : Finset I)
    (K : Ordered I A (Pattern 2 Λ)) : Prop where
  inside : neighborhood S ⊆ Λ
  collar : ∀ i ∈ neighborhood S, i ∉ S → i ∈ V.wall.pins
  fixed : ∀ u v : Draw Λ (∀ i, A i), V.wall.same u v → V.wall.same u (splice S R u v)
  rows : ∀ u v, V.wall.same u v → Rows K S R u v

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem Access.keep (h : Access (Λ := Λ) D J S R) (hu : J.same u v) :
    D.same u (splice S R u v) := by
  refine ⟨fun i hi => ?_,h.code _ _ hu⟩
  rw [spin]
  split
  · exact hu.1 i (h.pins i ‹_› hi)
  rfl

omit [Fintype I] [∀ i, Nonempty (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem Box.fits (h : Box V S R K) (ha : Access (Λ := Λ) D V.known S R) (x) :
    Fits (D.join V.wall) V.wall x x S R K := by
  have same (u v) (hu : (D.join V.wall).same x u) (hv : V.wall.same x v) :
      V.wall.same u v := ((D.right V.wall).same hu).symm.trans hv
  constructor
  · refine ⟨fun i hi => ⟨fun hj => ?_,fun hj => mem_union_right _ hj⟩,fun _ _ _ => rfl⟩
    rcases mem_union.mp hj with e|e
    · exact mem_union_left _ (ha.pins i hi e)
    exact e
  · exact ⟨h.inside,fun i hi he => ⟨mem_union_right _ (h.collar _ hi he),h.collar _ hi he,rfl⟩⟩
  · intro u v hu hv
    have he := same u v hu hv
    have hk := ha.keep ((V.known.left V.rim).same he)
    exact (hu.trans (Evidence.same_join.mpr ⟨hk,h.fixed _ _ he⟩)).2
  · intro u v hu hv
    exact (hv.trans (h.fixed _ _ (same u v hu hv).symm)).2
  intro u v hu hv
  exact ⟨h.rows _ _ (same u v hu hv),h.rows _ _ (same u v hu hv).symm⟩

theorem Box.trade {B : Type} {a : Draw Λ (∀ i, A i) → B}
    (h : Box V S R K) (ha : Access (Λ := Λ) D V.known S R)
    (hν : IsFreeBoundaryState betaChi ν) (hw : Carries w ν K f) (hv : Carries V.ref ν K g)
    (hf : ∀ u v, V.wall.same u v →
      f (splice S R u v)*g (splice S R v u) = f u*g v)
    (he : ∀ u v, V.wall.same u v → a (splice S R u v) = a v) (x) :
    (block S R).Trades w V.ref (D.join V.wall) V.wall x x a := by
  refine (h.fits ha x).trade hν hw hv ?_ ?_
  · exact fun u v hu hj => hf u v (((D.right V.wall).same hu).symm.trans hj)
  exact fun u v hu hj => he u v (((D.right V.wall).same hu).symm.trans hj)

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
