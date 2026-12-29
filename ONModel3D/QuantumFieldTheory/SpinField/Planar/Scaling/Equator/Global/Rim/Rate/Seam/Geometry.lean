module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Port
import Mathlib.Tactic.Linarith

/-! A slit across the lower square with two horizontal-roof endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate.Seam

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump Slit

variable {r q d u l : ℝ} {T : Set ℂ}

/-- The three free sides of the smaller square cut the lower buffer. -/
private def inner (r : ℝ) : Reach := ⟨-(r/2),r/2,-(r/2)⟩

private theorem port (hr : 0 < r) (hu : |u| = r/2) (ht : Disjoint T (Flat.room r r))
    (z : ℂ) (hz : Close (2*ρ*(r/2)) z ⟨u,0*u⟩) :
    (z ∈ Flat.bottom r r ↔ z.im < 0*z.re) ∧ z ∉ Flat.bar (r/8) (q*r) ∪ T := by
  have h₁ : |z.re-u| < r/100 := by
    have hz₀ : |z.re-u| < 2*ρ*(r/2) := hz.1
    rw [ρ] at hz₀
    linarith only [hz₀,hr]
  have h₂ : |z.im| < r := by
    have h : |z.im-0*u| < 2*ρ*(r/2) := hz.2
    rw [zero_mul,sub_zero,ρ] at h
    linarith only [h,hr]
  have h₃ : |z.re| < r := by
    have h := abs_add_le (z.re-u) u
    rw [sub_add_cancel,hu] at h
    linarith only [h,h₁,hr]
  have ha : z ∈ Flat.room r r := ⟨h₃,h₂⟩
  rw [zero_mul]
  refine ⟨⟨fun h => h.2,fun h => ⟨ha,h⟩⟩,?_⟩
  rintro (h|h)
  · have h₄ := abs_sub_le u z.re 0
    rw [sub_zero,sub_zero,abs_sub_comm u,hu] at h₄
    linarith only [h₄,h.1,h₁,hr]
  exact disjoint_left.mp ht h ha

private theorem near (hr : 0 < r) (hd : 0 < d) (hu : d < (r/2)/1000000)
    (he : d = gap q (r/2)/1000)
    (x : ℂ) (hx : x ∈ Flat.bottom r r) (hf : (inner r).face (-d) x)
    (hn : ¬ (inner r).face d x) (y : ℂ) (hy : y ∉ Flat.bottom r r)
    (hc : Close d x y) :
    ‖x-Complex.mk (-(r/2)) (0*(-(r/2)))‖ < gap q (r/2) ∨
      ‖x-Complex.mk (r/2) (0*(r/2))‖ < gap q (r/2) := by
  have hneg : x.im < 0 := hx.2
  have hm : y ∈ Flat.room r r := by
    obtain ⟨h₁,h₂,h₃⟩ := hf
    simp only [inner] at h₁ h₂ h₃
    obtain ⟨hl,hr'⟩ := abs_lt.mp hc.1
    obtain ⟨hb,ht⟩ := abs_lt.mp hc.2
    exact ⟨abs_lt.mpr ⟨by linarith only [h₁,hu,hr,hr'],by linarith only [h₂,hu,hr,hl]⟩,
      abs_lt.mpr ⟨by linarith only [h₃,hu,hr,ht],by linarith only [hneg,hb,hr,hu]⟩⟩
  have hpos : 0 ≤ y.im := le_of_not_gt fun h => hy ⟨hm,h⟩
  have h₀ : -d < x.im := by linarith only [(abs_lt.mp hc.2).1,hpos]
  rw [zero_mul,zero_mul]
  have hy' : |x.im - 0| ≤ 4*d := abs_le.mpr
    ⟨by linarith only [h₀,hd],by linarith only [hneg,hd]⟩
  rcases (inner r).edges hf hn with h|h|h
  · exact .inl (caught hd he (by change |x.re- -(r/2)| ≤ d at h; linarith only [h,hd]) hy')
  · exact .inr (caught hd he (by change |x.re-r/2| ≤ d at h; linarith only [h,hd]) hy')
  change |x.im- -(r/2)| ≤ d at h
  linarith only [(abs_le.mp h).2,hr,h₀,hu]

theorem slit (hr : 0 < r) (hq : 0 < q) (hu : q ≤ 1/8000)
    (ht : Disjoint T (Flat.room r r)) :
    Nonempty (SlitData q (r/2) (Flat.bar (r/8) (q*r)) (Flat.bottom r r) T) := by
  obtain ⟨hd,hd'⟩ := cover_gap hq hu (half_pos hr)
  let L := roof (r/2) (Flat.bar (r/8) (q*r)) (Flat.bottom r r) T (-(r/2)) 0
    (port hr (by rw [abs_neg,abs_of_pos (half_pos hr)]) ht)
  let P := roof (r/2) (Flat.bar (r/8) (q*r)) (Flat.bottom r r) T (r/2) 0
    (port hr (abs_of_pos (half_pos hr)) ht)
  have hp : 6*ρ*(r/2) ≤ ‖L.p-P.p‖ := by
    apply separated
    change 6*ρ*(r/2) ≤ r/2 - -(r/2)
    rw [ρ]
    linarith only [hr]
  refine (inner r).build_below (r/8) (half_pos hr) hd (by linarith only [hr,hd']) rfl L P hp
    ?_ ?_ ?_ ?_ (ht.mono_right inter_subset_left) (near hr hd hd' rfl)
  · rintro x ⟨hx,hy,hz⟩
    have he : x.im ≤ r/8 := by linarith only [hz,mul_le_mul_of_nonneg_right hu hr.le,hr]
    obtain ⟨hl,hu'⟩ := abs_lt.mp hx
    refine ⟨?_,?_,he⟩
    · simp only [Reach.face,inner]
      exact ⟨by linarith only [hl,hr,hd'],by linarith only [hu',hr,hd'],
        by linarith only [hy,hr,hd']⟩
    exact ⟨by linarith only [hr,hx],by rw [abs_of_nonneg hy]; linarith only [hr,he]⟩
  · rintro x hx hb ⟨h₁,h₂,h₃⟩
    simp only [inner] at h₁ h₂ h₃
    exact disjoint_left.mp ht hx ⟨abs_lt.mpr ⟨by linarith only [h₁,hd',hr],
      by linarith only [h₂,hd',hr]⟩,abs_lt.mpr ⟨by linarith only [h₃,hd',hr],
      by linarith only [hb,hr]⟩⟩
  · rintro x ⟨⟨hx,hy⟩,hz⟩ _
    exact ⟨⟨by linarith only [hr,hx],by linarith only [hr,hy]⟩,by linarith only [hr,show x.im < 0 from hz]⟩
  exact disjoint_left.mpr fun _ hx hy => hy.2.not_ge hx.2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate.Seam
end
