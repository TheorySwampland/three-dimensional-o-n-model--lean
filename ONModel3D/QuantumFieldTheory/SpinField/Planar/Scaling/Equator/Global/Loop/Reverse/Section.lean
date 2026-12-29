module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Slant
import Mathlib.Tactic.Linarith

/-! # Aligning the upper and lower horizontal sections

Adding a downward pointing segment keeps the original right endpoints
above the pivot. Below its translate the right endpoints all move by
the new segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

namespace Slant

variable {A B : Set ℂ} {a : Circle} {x y z : ℂ} {h r : ℝ}
variable (p : Slant A B a x h r)

include p

/-- A point on the tangent line through an interior point projects
to the left of the right endpoint at every intermediate height. -/
theorem project (hy : y ∈ A) (he : normal a z = normal a y)
    (hz : x.im ≤ z.im ∧ z.im ≤ y.im ∨ y.im ≤ z.im ∧ z.im ≤ x.im) :
    ∃ u : ℝ, u ≤ 0 ∧ z - (u:ℂ) ∈ A := by
  have hx : 0 < normal a x - normal a z :=
    sub_pos.mpr (he.trans_lt (p.upper (p.subset hy)))
  have ha := neg_pos.mpr p.down
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min p.radius (div_pos hx ha))
  let H := {w ∈ A | normal a z ≤ normal a w}
  have hc : Convex ℝ H := by
    intro u hu v hv s t hs ht hst
    refine ⟨p.source hu.1 hv.1 hs ht hst,?_⟩
    rw [normal_add,normal_smul,normal_smul]
    exact (show normal a z = s * normal a z + t * normal a z by
      rw [← add_mul,hst,one_mul]).trans_le (add_le_add
        (mul_le_mul_of_nonneg_left hu.2 hs) (mul_le_mul_of_nonneg_left hv.2 ht))
  have h1 : x.im ∈ Complex.im '' H := by
    refine ⟨x - (d:ℂ),⟨p.inner hd (lt_min_iff.mp hd').1,?_⟩,by simp⟩
    rw [normal_sub,normal_real]
    linarith only [(lt_div_iff₀ ha).mp (lt_min_iff.mp hd').2]
  have h2 : y.im ∈ Complex.im '' H := ⟨y,⟨hy,he.le⟩,rfl⟩
  have hi : Convex ℝ (Complex.im '' H) := hc.linear_image Complex.imLm
  have h3 : z.im ∈ Complex.im '' H := by
    rcases hz with h | h
    · exact hi.ordConnected.out h1 h2 h
    exact hi.ordConnected.out h2 h1 h
  obtain ⟨w,⟨hw,hw'⟩,hwz⟩ := h3
  have hwx : z.re ≤ w.re := by
    rw [normal_eq,normal_eq,hwz] at hw'
    apply le_of_mul_le_mul_left _ ha
    linarith only [hw']
  refine ⟨z.re-w.re,sub_nonpos.mpr hwx,?_⟩
  rwa [show z - ((z.re-w.re:ℝ):ℂ) = w by apply Complex.ext <;> simp [hwz]]

private theorem align {d : ℂ} (hsub : ∀ w ∈ A, w+d ∈ B)
    (hsec : ∀ u : ℝ, z - (u:ℂ) + d ∈ B → ∃ v : ℝ, v ≤ 0 ∧ z - (u:ℂ) - (v:ℂ) ∈ A) :
    z+d ∈ front B h ↔ z ∈ front A h := by
  constructor
  · rintro ⟨⟨u,hu,hz⟩,ho⟩
    rw [add_sub_right_comm] at hz
    obtain ⟨v,hv,hw⟩ := hsec u hz
    rw [sub_sub,← Complex.ofReal_add] at hw
    refine ⟨⟨u+v,⟨?_,by linarith only [hu.2,hv]⟩,hw⟩,fun hf => ho (hsub _ hf)⟩
    by_contra! ht
    have hp := hsub _ hw
    rw [← add_sub_right_comm] at hp hz
    have hh : z+d-((0:ℝ):ℂ) ∈ B :=
      (section_convex p.target (z+d)).ordConnected.out hp hz ⟨ht.le,hu.1⟩
    exact ho (by simpa using hh)
  rintro ⟨⟨u,hu,hz⟩,ho⟩
  refine ⟨⟨u,hu,by rw [add_sub_right_comm]; exact hsub _ hz⟩,fun hb => ?_⟩
  obtain ⟨v,hv,hw⟩ := hsec 0 (by simpa using hb)
  simp only [Complex.ofReal_zero,sub_zero] at hw
  have hh : z-((0:ℝ):ℂ) ∈ A :=
    (section_convex p.source z).ordConnected.out hw hz ⟨hv,hu.1⟩
  exact ho (by simpa using hh)

theorem top (hz : x.im ≤ z.im) : z ∈ front B h ↔ z ∈ front A h := by
  suffices z+0 ∈ front B h ↔ z ∈ front A h by simpa using this
  refine p.align (fun w hw => by simpa using p.subset hw) ?_
  intro u hu
  rw [add_zero] at hu
  obtain ⟨s,hs,hw⟩ := (p.segment _).mp hu
  refine p.project hw ?_ (.inl ⟨?_,?_⟩)
  · rw [normal_sub a (_ - _),normal_tangent,sub_zero]
  · simpa using hz
  rw [Complex.sub_im (_ - _),tangent_im]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hs.1 p.down.le]

theorem bottom (hz : z.im ≤ x.im) :
    z + h • (a:ℂ) ∈ front B h ↔ z ∈ front A h := by
  refine p.align (fun _ hw => p.move ⟨p.width.le,le_rfl⟩ hw) ?_
  intro u hu
  obtain ⟨s,hs,hw⟩ := (p.segment _).mp hu
  refine p.project hw ?_ (.inr ⟨?_,?_⟩)
  · rw [normal_sub a (_ + _),normal_add,normal_tangent,normal_tangent,sub_zero,add_zero]
  · rw [Complex.sub_im (_ + _),Complex.add_im,tangent_im,tangent_im]
    linarith only [mul_le_mul_of_nonpos_right hs.2 p.down.le]
  simpa using hz

end Slant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
