module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Transported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Program

/-! Run one cut program in two charts. All contractions use the same
finite order table, even if the native chain centres coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open Atlas (openDomain)
open QFTInfra.Foundation (radius)
variable {κ J : Type} [CommRing J] {z w u : Atlas.Space}
    {x y : Space J} {L : Space J →ₗ[J] J}
    {n i : ℕ} {B : Spacing} {q : Sphere}

theorem Carries.one : Carries z w (1 : Space J) 1 := by
  have h := Carries.prod (s := (∅ : Finset ℕ)) (a := fun _ => (1 : Space J))
    (b := fun _ => (1 : Space J)) (z := z) (w := w) (by simp)
  rwa [prod_empty] at h

variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J)) (F : Frame κ)
    {s : Diagram.Shape} {a p r : Diagram.Data s} {v : Diagram.Chain s → Atlas.Space}

set_option maxHeartbeats 1200000 in
theorem carry_program (hz : ‖z‖ = 1) (hc : Compatible L (induced L z w) z w)
    (hu : ∀ i, ‖v i‖ = 1)
    (hl : ∀ i, Carries z w (token J (p.1 i)) (token J (r.1 i)))
    (ht : ∀ i, usable (v i) z (a.2 i) F.ratio (s.2.2 i))
    (ht' : ∀ i, usable (v i) w (a.2 i) F.ratio (s.2.2 i))
    (ho : Borel.order F.protect F.ratio.val p = Borel.order F.protect F.ratio.val r) :
    Carries z w
      (Source.value L (token J ∘ labels b F.ratio a p v z) (Book.key D)
        ((b.scheme s).program F.protect F.ratio.val p))
      (Source.value L (token J ∘ labels b F.ratio a r v w) (Book.key D)
        ((b.scheme s).program F.protect F.ratio.val r)) := by
  have h (n : ℕ) (i : Diagram.Branch s) :
      Carries z w
        (Source.value L (token J ∘ labels b F.ratio a p v z) (Book.key D)
          ((b.scheme s).build F.protect F.ratio.val p n i))
        (Source.value L (token J ∘ labels b F.ratio a r v w) (Book.key D)
          ((b.scheme s).build F.protect F.ratio.val p n i)) := by
    induction n generalizing i with
    | zero =>
      simp only [Cut.Scheme.build,Source.word,Multiset.map_zero,Multiset.prod_zero]
      exact Carries.one
    | succ n ih =>
      cases i with
      | inl i =>
        simp only [Cut.Scheme.build,Cut.Scheme.step,Source.word,Multiset.map_singleton,
          Multiset.prod_singleton]
        exact hl i
      | inr i =>
        rw [Cut.Scheme.build,Cut.Scheme.step,wall,wall,Source.merge,Source.merge]
        exact Carries.through b D (Carries.prod fun j _ => ih j) (hu i) hz hc F.ratio_ge
          (ht i) (ht' i) le_rfl
  rw [← Borel.invariant (b.scheme s) ho,Cut.Scheme.program,Source.merge,Source.merge]
  exact Carries.prod fun i _ => h _ i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
