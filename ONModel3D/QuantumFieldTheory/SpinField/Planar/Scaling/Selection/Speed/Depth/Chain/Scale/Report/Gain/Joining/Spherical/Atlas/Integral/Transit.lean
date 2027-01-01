module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Integral.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Switch

/-! Compose a physical leg with any joint chart transfer. Support
is transported on the level of closed windows before composing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point)
open Filter MeasureTheory Set
open scoped Topology Classical

namespace Integral

variable {D E : Set (Point 2)} {T S : Point 2 → Point 2} {w v : Point 2 → ℝ}

open Critical
open Letter.Packet.Field.Plane (mirrorTest mirror_test_apply)

variable {Δ : ℝ} {a : Fin 2} {f : RealTest} {g : SpinTest 2}

theorem Leg.affine {r : Spacing} {b : Point 2} (hu : MeasurableSet D)
    (hc : HasCompactSupport ⇑f) (hf : Function.support ⇑f ⊆ D) :
    Leg Δ D (fun x => r.val • x + b) (fun _ => r.val) a f
      (move Δ r b (componentTest (N := 2) a f)) := by
  have hs : Function.support ⇑(componentTest (N := 2) a f) ⊆ Function.support ⇑f :=
    fun x hx h => hx (show f x • EuclideanSpace.single a (1:ℝ) = 0 by rw [h,zero_smul])
  have hh : HasCompactSupport ⇑(componentTest (N := 2) a f) :=
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (hs.trans (subset_tsupport _)) (isClosed_tsupport _))
  refine ⟨Integral.affine _ r.property _,hu,
    Transformation.Similarity.test_compact 1 (by simp) _ _ _ hh,
    hf,?_,fun x _ => move_apply ..⟩
  intro y hy
  obtain ⟨x,rfl⟩ := Planar.Recovery.Smooth.Exterior.Ball.shift_onto r.property b y
  refine ⟨x,hf (hs ?_),rfl⟩
  intro he
  exact hy ((move_apply _ _ _ _ x).trans (by rw [he,smul_zero]))

theorem Leg.joint {J : Type} {μ : FieldLaw 2} {p q : J → SpinTest 2}
    (j : J) (l : Leg Δ D T w a f (p j)) (hp : IsCompact D)
    (hs : Valid E S v) (he : MapsTo T D E) (h : Joint μ Δ p q E S v) :
    Leg Δ D (S ∘ T) (fun x => v (T x) * w x) a f (q j) := by
  refine ⟨l.valid.chain hs he,l.domain,h.compact j,l.source,?_,?_⟩
  · have ht : tsupport ⇑(p j) ⊆ T '' D :=
      closure_minimal l.support (hp.image_of_continuousOn fun x hx =>
        (l.valid.diff x hx).continuousAt.continuousWithinAt).isClosed
    rw [Set.image_comp]
    exact ((subset_tsupport _).trans (h.support j)).trans (Set.image_mono ht)
  intro x hx
  rw [Function.comp_apply,h.point j _ (he hx),l.point x hx,
    Real.mul_rpow (hs.pos _ (he hx)).le (l.valid.pos _ hx).le,smul_smul]

theorem Leg.reflect (l : Leg Δ D T w a f g) :
    Leg Δ D (Collision.Mirror.point (1/2) ∘ T) w a f (mirrorTest g) := by
  let M := Collision.Mirror.point (1/2)
  have hM := Collision.Mirror.point_involutive (1/2)
  have hD := Integral.mirror (1/2) Set.univ
  have ht : Continuous M := continuous_iff_continuousAt.mpr fun x =>
    (hD.diff x (Set.mem_univ _)).continuousAt
  have hs : Function.support ⇑(mirrorTest g) ⊆ M '' Function.support ⇑g := by
    intro x hx
    exact ⟨M x,fun he => hx ((mirror_test_apply g x).trans he),hM x⟩
  have hc : HasCompactSupport ⇑(mirrorTest g) :=
    (l.compact.isCompact.image ht).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (hs.trans (Set.image_mono (subset_tsupport _)))
        (l.compact.isCompact.image ht).isClosed)
  refine ⟨?_,l.domain,hc,l.source,?_,?_⟩
  · simpa only [one_mul] using l.valid.chain hD (fun _ _ => Set.mem_univ _)
  · rw [Set.image_comp]
    exact hs.trans (Set.image_mono l.support)
  intro x hx
  rw [Function.comp_apply,mirror_test_apply,hM,l.point x hx]

end Integral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
