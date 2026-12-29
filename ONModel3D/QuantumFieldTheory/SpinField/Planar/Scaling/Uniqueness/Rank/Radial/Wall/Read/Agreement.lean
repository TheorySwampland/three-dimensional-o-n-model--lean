module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Box

/-! Read the same heat bond at different reference radii. The insertions
agree on the shared exterior by exact lattice orthogonality, before
removing the lattice cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Planar.Recovery
open Critical.Interaction
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Barrier.Compact (Weak StrongOn Retained)
open Thermal.Bond (Vector D P D_pos norm_P probe direction)
open scoped BoundedContinuousFunction

variable {v w : Magnetic Q} {ρ K : ℝ} {p : Ultrafilter ℕ} {t : Spacing}
    {F : Thermal.Bond.Test} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

theorem exterior_induction {m : Magnetic Q → Prop} {z : Magnetic Q}
    (hz : AEStronglyMeasurable[info exterior] z Q.toMeasure) (hc : IsClosed {x | m x})
    (h : ∀ F : Thermal.Bond.Test, Cylinder exterior F → m (probe Q F)) :
    m z := by
  suffices z ∈ closure {x | m x} by rwa [hc.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨Y,hY,hh⟩ := Wall.approximate hz hε
  exact ⟨probe Q Y,h Y hY,hh⟩

theorem Origin.agrees (hν : IsFreeBoundaryState betaChi ν)
    (sc : Scales Q Δ) (hs : s.val ≤ 1)
    (hw : Origin ν hS f hu p t w) (hv : Origin ν hS f hu p (Dilation.mesh s t) v)
    {z : Magnetic Q} (hz : AEStronglyMeasurable[info exterior] z Q.toMeasure) :
    ⟪back sc (Dilation.mesh s t) v,action sc (reciprocalScale s) z⟫_ℝ =
      ⟪back sc t w,z⟫_ℝ := by
  refine exterior_induction (m := fun x =>
    ⟪back sc (Dilation.mesh s t) v,action sc (reciprocalScale s) x⟫_ℝ =
    ⟪back sc t w,x⟫_ℝ) hz
    (isClosed_eq (continuous_const.inner (action sc _).continuous)
      (continuous_const.inner continuous_id)) fun Y hY => ?_
  have hr := (resized_cylinder hY Δ (reciprocalScale s)).1
  have h₁ : AEStronglyMeasurable[info exterior]
      (probe Q (resize Δ (reciprocalScale s) Y)) Q.toMeasure := by
    refine (cylinder_probe hr Q).mono (info_mono ?_)
    intro x hx
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      ((one_le_inv₀ s.property).mpr hs) (by norm_num)) hx
  have he : Dilation.mesh (reciprocalScale s) (Dilation.mesh s t) = t :=
    Subtype.ext (inv_mul_cancel_left₀ s.property.ne' _)
  rw [action_probe,back_pair sc _ v h₁,back_pair sc _ w (cylinder_probe hY Q),
    action_probe,action_probe,← resize_mul,he]
  have ho := (resized_cylinder hY Δ t).2
  have ho' : Outside ((Dilation.mesh s t).val/4) (resize Δ t Y) :=
    Outer.outside (div_le_div_of_nonneg_right (mul_le_of_le_one_left t.property.le hs)
      (by norm_num)) ho
  exact tendsto_nhds_unique (hv.pair hν ho') (hw.pair hν ho)

theorem Origin.first (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (hw : Origin ν hS f h.pos p unit w)
    (hv : StrongOn hS f h.pos p (fun i => direction ν (Thermal.Bond.width 1 (u i)) 0) v)
    (ho : Germ 1 v) :
    back sc unit w = v := by
  have hm : AEStronglyMeasurable[info exterior] (back sc unit w - v) Q.toMeasure :=
    ((restrict_measurable exterior (action sc (reciprocalScale unit) w)).sub
      (exterior_prediction ho)).congr (Lp.coeFn_sub _ _).symm
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,sub_eq_zero]
  refine exterior_induction (m := fun x => ⟪back sc unit w,x⟫_ℝ = ⟪v,x⟫_ℝ)
    hm (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)) fun Y hY => ?_
  have hs := Barrier.Compact.from_strong hk (Thermal.Bond.strong_read hS f h.pos ν Q Y)
  have hp := hw.pair hν (resized_cylinder hY Δ unit).2
  have he : resize Δ unit Y = Y := resize_one Δ Y
  rw [he] at hp
  rw [back_pair sc unit w (cylinder_probe hY Q),action_probe,he]
  have hh := (resized_cylinder hY Δ unit).2
  rw [he] at hh
  exact tendsto_nhds_unique hp ((hv.inner h.limit.1 hk hs).congr fun i =>
    direction_pair hν hS f (h.pos i) hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
