module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Slice

/-! Local supremum norms suffice for smooth dependence on a
logarithmic length. Every occurrence inside the spin integral
will be supported on a common compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile (amp codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff BoundedContinuousFunction

namespace Response

open Selection.Network.Table (Label)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Frame} {X Y : E → Observable}

open Equator.Quiet.Profile.Insertion (cut_smooth)
open scoped Classical

variable {f g : E → Point 2 → ℝ}

structure Family (f : E → Point 2 → ℝ) : Prop where
  spatial : ∀ e, Continuous (f e)
  single : ∀ y, ContDiff ℝ ∞ (fun e => f e y)
  restrict : ∀ (K : Set (Point 2)) [CompactSpace K],
    ContDiff ℝ ∞ (fun e => (⟨fun y => f e y.val,(spatial e).comp continuous_subtypeVal⟩ : C(K,ℝ)))

namespace Family

theorem constant {a : Point 2 → ℝ} (h : Continuous a) : Family (fun _ : E => a) :=
  ⟨fun _ => h,fun _ => contDiff_const,fun _ _ => contDiff_const⟩

theorem add (h : Family f) (k : Family g) : Family (fun e => f e + g e) :=
  ⟨fun e => (h.spatial e).add (k.spatial e),fun y => (h.single y).add (k.single y),
    fun K _ => (h.restrict K).add (k.restrict K)⟩

theorem mul (h : Family f) (k : Family g) : Family (fun e => f e * g e) :=
  ⟨fun e => (h.spatial e).mul (k.spatial e),fun y => (h.single y).mul (k.single y),
    fun K _ => (h.restrict K).mul (k.restrict K)⟩

theorem map (h : Family f) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    Family (fun e y => a (f e y)) :=
  ⟨fun e => ha.continuous.comp (h.spatial e),fun y => ha.comp (h.single y),
    fun K _ => (smooth_lift ha).comp (h.restrict K)⟩

theorem pre (h : Family f) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → E} (ha : ContDiff ℝ ∞ a) : Family (fun e => f (a e)) :=
  ⟨fun _ => h.spatial _,fun y => (h.single y).comp ha,fun K _ => (h.restrict K).comp ha⟩

theorem joint (h : ContDiff ℝ ∞ (Function.uncurry f)) : Family f := by
  refine ⟨fun _ => h.continuous.comp (continuous_const.prodMk continuous_id),
    fun _ => h.comp (contDiff_id.prodMk contDiff_const),?_⟩
  intro K _
  exact smooth_slice (⟨Subtype.val,continuous_subtypeVal⟩ : C(K,Point 2)) h

theorem field (h : Family f) (hρ : 0 < F.ρ) {K : Set (Point 2)} (hk : IsCompact K)
    (hs : ∀ e y, y ∉ K → f e y = 0) : Smooth (fun e => F.field (f e)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨T,ht⟩ := field_operator hρ hk
  exact ⟨fun e => Source.Insertion.field_measurable F (h.spatial e).measurable,
    _,T.contDiff.comp (h.restrict K),fun e => ht _ (h.spatial e) (hs e)⟩

end Family
end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
