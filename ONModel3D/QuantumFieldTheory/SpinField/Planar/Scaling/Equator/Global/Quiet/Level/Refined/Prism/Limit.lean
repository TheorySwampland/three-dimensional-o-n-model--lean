module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Prism.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Prism.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The spatial separation estimate survives removal of both
compact cutoffs on the original density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Prism

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open Collision.Mirror (point point_apply reflect reflect_apply)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Recovery.Strong.Magnetic (info info_le)
open scoped Topology Matrix ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R A L : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}
    {X : Lp ℝ 2 Q.toMeasure} {F : Point 2 → ℝ} {f : RealTest}

theorem limits (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (h : Upper (3-Δ) A F)
    (hX : DensityReads hu (future.indicator F) X)
    (hg : ∀ x ∈ future, F x ≠ 0 → x 2 ≤ -(R/2))
    (hm : ∀ n, (∫ x, h.cut n x) ≤ L) :
    AEStronglyMeasurable[info future] (⇑(Quarter.turn ht hr X)) Q.toMeasure ∧
    Quarter.reflection (Quarter.turn ht hr X) ≤ R^(-2*Δ)*(2*L)^2 := by
  let Y := fun n => Quarter.turn ht hr (reading hu (h.cut n))
  have hw (n : ℕ) : ∃ g : RealTest, Collision.Window g ∧ (∀ x, g x ≠ 0 → R/2 ≤ x 0) ∧
      (∫ x, g x) = 2 * ∫ x, h.cut n x ∧ Y n = reading hu g := by
    refine window hu ht hr (h.exhaust.window n) fun x hx => hg x ?_ ?_
    · exact h.cut_support n (subset_tsupport _ hx)
    intro he
    apply hx
    rw [Upper.cut_apply,he,zero_mul]
  have hl : Tendsto Y atTop (𝓝 (Quarter.turn ht hr X)) :=
    ((Quarter.turn ht hr).continuous.tendsto X).comp
      (hX.limit ⟨hΔ.1,by linarith only [hΔ.2]⟩ h.exhaust)
  refine ⟨(isClosed_aestronglyMeasurable (info_le future)).mem_of_tendsto hl
    (.of_forall fun n => ?_),?_⟩
  · obtain ⟨g,hg,hs,_,he⟩ := hw n
    rw [he]
    exact measurable hu hR hg hs
  let J := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ hr
  rw [reflected hr]
  refine le_of_tendsto (hl.inner (𝕜 := ℝ) ((J.continuous.tendsto _).comp hl))
    (.of_forall fun n => ?_)
  change ⟪Y n,Lp.compMeasurePreserving _ hr (Y n)⟫_ℝ ≤ _
  obtain ⟨g,hg,hs,hm',he⟩ := hw n
  rw [← reflected hr,he]
  refine (covariance hu hr hΔ.1 hR hg.2 hs).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg hg.2) ?_ 2) (by positivity))
  rw [hm']
  exact mul_le_mul_of_nonneg_left (hm n) (by norm_num)

theorem turn_norm (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (X : Lp ℝ 2 Q.toMeasure) : ‖Quarter.turn ht hr X‖ ≤ 2*‖X‖ := by
  let J := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ hr
  let K := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ (ht (-(π/2)))
  change ‖K (X + J X)‖ ≤ _
  rw [K.norm_map,two_mul]
  exact (norm_add_le _ _).trans_eq (by rw [J.norm_map])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Prism
