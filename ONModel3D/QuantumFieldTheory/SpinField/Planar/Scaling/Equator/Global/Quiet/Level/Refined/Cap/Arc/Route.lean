module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Every compact positive generator occurs at the far end of a path starting entirely outside the chosen disk. -/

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

theorem distant (a : Test Q c) (d : Scalar.Law Q c Δ) (R : ℝ) :
    ∃ w : ℂ, 4*R < w.im ∧ (a.offset d.conformal w).Good (-(π/2)) := by
  obtain ⟨B,hB⟩ := (IsCompact.image a.support (continuous_apply 2)).bddAbove
  let w : ℂ := ⟨0,max (4*R) B + 1⟩
  have hw : w.im = max (4*R) B + 1 := rfl
  refine ⟨w,by rw [hw]; linarith only [le_max_left (4*R) B],fun x hx => ?_⟩
  have hn : (x + planeLift w) 2 ≤ B := hB ⟨_,a.shifted_support hx,rfl⟩
  change x 2 + w.im ≤ B at hn
  rw [hw] at hn
  simp only [tiltMatrix_zero,cos_neg,cos_pi_div_two,sin_neg,sin_pi_div_two,zero_mul]
  linarith only [hn,le_max_right (4*R) B]

theorem inside (h : b.Good (π/2)) (hθ : θ ∈ Ioo 0 (π/2)) : b.Good θ := by
  intro x hx
  have he := h _ hx
  rw [tiltMatrix_zero,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,zero_add] at he
  rw [tiltMatrix_zero]
  have hc := cos_pos_of_mem_Ioo ⟨by linarith only [hθ.1,pi_pos],hθ.2⟩
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (half_lt_self pi_pos))
  exact add_pos (mul_pos hc (b.upper x hx)) (mul_pos hs he)

theorem outside (hR : 0 < R) (hw : 4*R < w.im)
    (d : Scalar.Law Q c Δ) (h : b.Good (π/2)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Focus.Outside R (Relocate.moved 0 (point b d w t).f) := by
  filter_upwards [(b.good.and (b.nearby h)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with t ht x _ hx
  have h₁ : planeLift 0 = 0 := by ext i; fin_cases i <;> simp [planeLift]
  rw [Relocate.moved,h₁,add_zero,point_eq ht.1] at hx
  have hz := (b.turn d.tilts ht.1).shifted_support (w := -w) (x := x) (subset_closure hx)
  have hp := b.join d.tilts ht.1 ht.2 _ hz
  rw [tiltMatrix_zero,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,zero_add] at hp
  change 0 < x 2 + (-w).im at hp
  rw [Complex.neg_im] at hp
  have hm := (norm_le_pi_norm (x-planeLift (Disk.pole R)) 2).trans (Collision.norm_le_radius _)
  change ‖x 2 - -R‖ ≤ _ at hm
  rw [Real.norm_eq_abs] at hm
  linarith only [(le_abs_self _).trans hm,hR,hw,hp]

omit [CompleteSpace H] in
theorem route (j : space Q →ₗᵢ[ℂ] H) (a : Test Q c) (d : Scalar.Law Q c Δ) (hR : 0 < R) :
    ∃ (b : Test Q c) (w : ℂ), b.Good (π/2) ∧
      path j b d w (π/2) = Fast.vector j a ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Focus.Outside R (Relocate.moved 0 (point b d w t).f) := by
  obtain ⟨w,hw,h₀⟩ := distant a d R
  let b := (a.offset d.conformal w).turn d.tilts h₀
  have hb : b.Good (π/2) := (a.offset d.conformal w).upright d.tilts h₀
  refine ⟨b,w,hb,?_,outside hR hw d hb⟩
  have he : (point b d w (π/2)).wave = a.wave := by
    rw [point_eq hb,Scalar.Test.offset_wave,show (b.turn d.tilts hb).wave =
      (a.offset d.conformal w).wave from (a.offset d.conformal w).back d.tilts h₀,
      ← (a.offset d.conformal w).offset_wave d.conformal (-w),a.twice d.conformal w]
  rw [path,Fast.vector,Fast.vector,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc
end
