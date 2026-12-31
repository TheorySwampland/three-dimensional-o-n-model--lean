module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Fold.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relocate.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Actual
import Mathlib.Tactic.Linarith

/-! For a compact source and a bounded spacetime region use
one large spatial displacement for both. The translated source
lies on the positive side and the original region is covered by
the translated right wedge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Filter Set Real Perturb
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology InnerProductSpace ComplexConjugate

open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Modular.Table (translation translate_eq)
open Planar.Recovery.Plane.Footprint (planeLift)
open Refined.Relocate (moved)
open scoped ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : H} {T : Translation H} {F : QFTInfra.Foundation.Point 2 → ℝ}

theorem shift_exists (R : Set Point) (hr : Bornology.IsBounded R) (hs : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) (hn : ∀ x, 0 ≤ F x) :
    ∃ w : ℂ, Interior (moved w F) ∧ R ⊆ (fun p => p + plane w) '' region (const 0) := by
  obtain ⟨a,ha⟩ := hr.subset_ball 0
  obtain ⟨b,hb⟩ := hc.isCompact.isBounded.subset_ball 0
  let w : ℂ := ⟨0,-(max a b + 1)⟩
  refine ⟨w,⟨hs.comp (contDiff_id.add contDiff_const),
    hc.comp_homeomorph (Homeomorph.addRight (planeLift w)),fun _ => hn _,?_⟩,?_⟩
  · intro x hx
    have he : ‖x + planeLift w‖ < b :=
      mem_ball_zero_iff.mp (hb (subset_tsupport F hx))
    have hg := (norm_le_pi_norm (x + planeLift w) 2).trans_lt he
    change ‖x 2 + -(max a b + 1)‖ < b at hg
    rw [Real.norm_eq_abs] at hg
    linarith only [(abs_lt.mp hg).1,le_max_right a b]
  intro p hp
  refine ⟨p - plane w,?_,sub_add_cancel ..⟩
  have he := mem_ball_zero_iff.mp (ha hp)
  have h₁ : ‖p.1‖ < a := (norm_fst_le p).trans_lt he
  have h₂ : ‖p.2.2‖ < a := ((norm_snd_le p.2).trans (norm_snd_le p)).trans_lt he
  rw [region_const]
  change 0 < p.1 - -(max a b + 1) ∧ 0 < p.2.2 - -(max a b + 1)
  rw [Real.norm_eq_abs] at h₁ h₂
  exact ⟨by linarith only [(abs_lt.mp h₁).1,le_max_left a b],
    by linarith only [(abs_lt.mp h₂).1,le_max_left a b]⟩

theorem push_cyclic {M N : VonNeumannAlgebra H} (U : Motion H) (hi : N ≤ conjugate U M)
    (h : Cyclic M.commutant ξ) : Cyclic N.commutant (U ξ) := by
  intro x
  obtain ⟨y,rfl⟩ := U.surjective x
  refine closure_minimal ?_ (isClosed_closure.preimage U.continuous) (h y)
  rintro _ ⟨A,rfl⟩
  apply subset_closure
  have hm : U.conjStarAlgEquiv A.val ∈ (conjugate U M).commutant := by
    rw [conjugate_commutant,mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact A.property
  have hn : U.conjStarAlgEquiv A.val ∈ N.commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun B hb =>
      VonNeumannAlgebra.mem_commutant_iff.mp hm _ (hi hb)
  refine ⟨⟨_,hn⟩,?_⟩
  change U (A.val (U.symm (U ξ))) = U (A.val ξ)
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem covering (ht : T.Covariant G.net.alg) {R : Set Point} {w : ℂ}
    (hr : R ⊆ (fun p => p + plane w) '' region (const 0))
    (h : Cyclic (G.net.cut 0).commutant ξ) :
    Cyclic (G.net.alg R).commutant (T.op (plane w) ξ) := by
  refine push_cyclic (translation T (plane w)) ?_ h
  change G.net.alg R ≤ conjugate _ (G.net.alg (region (const 0)))
  rw [translate_eq ht]
  exact G.net.mono hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
