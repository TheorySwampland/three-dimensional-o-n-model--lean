module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Common spherical and angular bounds for all nearby rotated and translated windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc


open Critical Critical.Interaction Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Scalar (Test Placement)
open scoped Topology InnerProductSpace Matrix

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ A s R θ : ℝ}
    {G : Ground H} {U : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    {d : Scalar.Law Q c Δ} {b : Test Q c} {w : ℂ}

theorem weight (θ Δ : ℝ) (x : Point 2) :
    Sphere.weight (3-Δ) (tiltMatrix θ *ᵥ x) = Sphere.weight (3-Δ) x := by
  unfold Sphere.weight
  rw [Stress.Geometry.interaction_radius,Stress.Geometry.interaction_radius,
    Stress.Geometry.radius_mulVec (tiltMatrix_orthogonal θ)]

theorem bound (b : Test Q c) (d : Scalar.Law Q c Δ) (w : ℂ) (hΔ : Δ ∈ Ioo (0:ℝ) 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ θ, b.Good θ → Upper (3-Δ) A (point b d w θ).f := by
  obtain ⟨A,hA,hb⟩ := Cross.bound b Δ
  refine ⟨Relocate.coefficient ‖-w‖ A (3-Δ),by unfold Relocate.coefficient; positivity,
    fun θ h => ?_⟩
  let a := b.turn d.tilts h
  have ha : Upper (3-Δ) A a.f := by
    refine ⟨(a.f.smooth ⊤).contDiffOn,a.positive,fun x => ?_⟩
    have hh := hb.le (tiltMatrix (-θ) *ᵥ x)
    rw [weight] at hh
    exact hh
  have eq : ⇑(point b d w θ).f = Relocate.moved (-w) a.f := by
    rw [point_eq h]
    exact funext fun x => Relocate.shift_apply ..
  rw [eq]
  exact Relocate.upper le_rfl (by linarith only [hΔ.2]) ha hA.le

theorem gap (h : b.Good θ) (d : Scalar.Law Q c Δ) (R : ℝ) (w : ℂ) :
    ∃ s ∈ Ioc (0:ℝ) 1, ∀ᶠ u in 𝓝 θ, ∀ x ∈ tsupport ⇑(point b d w u).f,
      s*((x 2+R)/x 0) ≤ 1 := by
  let F := fun t (x : Point 2) => ((tiltMatrix t *ᵥ x) 2+w.im+R)/(tiltMatrix t *ᵥ x) 0
  have hc (x : Point 2) (hx : x ∈ tsupport ⇑b.f) :
      ContinuousAt (fun z : ℝ × Point 2 => F z.1 z.2) (θ,x) := by
    have hp := (h x hx).ne'
    unfold F
    simp only [tiltMatrix_two,tiltMatrix_zero] at hp ⊢
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hp
  obtain ⟨B,hB⟩ := (b.support.image_of_continuousOn
    (show ContinuousOn (F θ) (tsupport ⇑b.f) from fun x hx =>
      ((hc x hx).comp (f := fun y => (θ,y)) (by fun_prop)).continuousWithinAt)).bddAbove
  let L := max 1 (B+1)
  have hl : 1 ≤ L := le_max_left ..
  have hl' := zero_lt_one.trans_le hl
  have ha : ∀ᶠ t in 𝓝 θ, ∀ x ∈ tsupport ⇑b.f, F t x < L := by
    refine IsCompact.eventually_forall_of_forall_eventually b.support ?_
    intro x hx
    exact (hc x hx).eventually (gt_mem_nhds
      ((lt_add_of_le_of_pos (hB ⟨_,hx,rfl⟩) zero_lt_one).trans_le (le_max_right _ _)))
  refine ⟨L⁻¹,⟨inv_pos.mpr hl',inv_le_one_of_one_le₀ hl⟩,?_⟩
  filter_upwards [near h,ha] with t ht hh x hx
  rw [point_eq ht] at hx
  have hz := (b.turn d.tilts ht).shifted_support hx
  have hv := hh _ (b.rotated_support (θ := t) hz)
  unfold F at hv
  rw [tiltMatrix_tilt,add_neg_cancel,tiltMatrix_id,Matrix.one_mulVec] at hv
  change (x 2+(-w).im+w.im+R)/(x 0+0) < L at hv
  rw [Complex.neg_im,neg_add_cancel_right,add_zero] at hv
  rw [inv_mul_le_iff₀ hl',mul_one]
  exact hv.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc
end
