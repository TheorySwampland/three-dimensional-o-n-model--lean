module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cross.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Origin.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Chart.Disk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Positive compact tests rotated through one quadrant yield all vacuum perturbations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cross

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (future space)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (reflect point point_apply reflect_apply)
open Cap.Scalar (Test generated generators)
open UniqueCFT.Modular (Cyclic standard)
open scoped Topology Matrix ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ A ε : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {d : Scalar.Law Q c Δ} {F : Point 2 → ℝ}
    {X : Lp ℝ 2 Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

open Origin (Behind)
open NonGaussian (betaChi)
open Level.Even.Sign (antipode)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion)
open Cap.Scalar (Placement)

theorem bound (a : Test Q c) (Δ : ℝ) : ∃ A : ℝ, 0 < A ∧ Upper (3-Δ) A a.f := by
  have hc : Continuous (fun x => a.f x / Sphere.weight (3-Δ) x) :=
    a.f.continuous.div (Sphere.smooth_weight _).continuous fun _ => (Sphere.weight_pos _ _).ne'
  obtain ⟨D,hD⟩ := (a.support.image hc).bddAbove
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),(a.f.smooth ⊤).contDiffOn,a.positive,fun x => ?_⟩
  by_cases hx : a.f x = 0
  · rw [hx]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Sphere.weight_pos _ _).le
  exact (div_le_iff₀ (Sphere.weight_pos _ _)).mp
    ((show a.f x / Sphere.weight (3-Δ) x ≤ D from hD ⟨x,subset_closure hx,rfl⟩).trans (le_max_right _ _))

theorem behind (a : Test Q c) (h : a.Good (-(π/2))) : Behind a.f := by
  by_cases hs : (tsupport ⇑a.f).Nonempty
  · obtain ⟨x,hx,hm⟩ := a.support.exists_isMaxOn hs (continuous_apply 2).continuousOn
    have he := h x hx
    simp only [tiltMatrix_zero,cos_neg,cos_pi_div_two,sin_neg,sin_pi_div_two,zero_mul] at he
    refine ⟨-x 2,by linarith only [he],fun y _ hy => ?_⟩
    rw [neg_neg]
    exact hm (subset_closure hy)
  exact ⟨1,one_pos,fun x _ hx => (hs ⟨x,subset_closure hx⟩).elim⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    [CompleteSpace H] {G : Ground H} {U : Motion H} {k : Keeps Q antipode}

theorem half (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (d : Scalar.Law Q c Δ) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (g : Placement G j U d k)
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} (ha : Fan.Acts (G.net.cut 0) j hm c) :
    Full g.half := by
  intro a h
  let b := a.turn d.tilts h
  have ho : Behind b.f := behind b (by
    intro x hx
    exact a.upper _ (a.rotated_support (θ := π/2) hx))
  obtain ⟨A,hA,hb⟩ := bound b Δ
  have hv : DensityReads d.unit (future.indicator ⇑b.f) (Level.reading d.unit b.f) := by
    refine ⟨A,fun _ => b.f,⟨fun _ => b.window,fun _ => hb.le,fun x => ?_⟩,tendsto_const_nhds⟩
    have he : future.indicator ⇑b.f x = b.f x := by
      by_cases hx : x ∈ future
      · rw [indicator_of_mem hx]
      rw [indicator_of_notMem hx]
      exact (not_ne_iff.mp (fun h₁ => hx (b.upper _ (subset_closure h₁)))).symm
    rw [he]
    exact tendsto_const_nhds
  obtain ⟨_,_,hl⟩ := id hQ
  have hr := Planar.Recovery.Plane.mirror_preserving hν hS hl
  obtain ⟨hy,hk⟩ := Origin.magnetic j d hr ⟨hΔ.1,by linarith only [hΔ.2]⟩ hb ho hv
  have he := Quarter.window hν hS hp hQ hn hΔ d.regular ha hb hA ho.outside hv
  have hx : MemLp (fun w => exp (Level.reading d.unit b.f w)) 2 Q.toMeasure :=
    b.finite.ae_eq ((reading_ae d.unit _).symm.fun_comp exp)
  have h₁ := he.reads (hr := hr) (mul_pos hA (prepareScale_pos Δ)) g.unit g.angular hx hy
  rw [expVector_congr hx b.finite (reading_ae d.unit _)] at h₁
  exact ⟨_,hk,h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cross
end
