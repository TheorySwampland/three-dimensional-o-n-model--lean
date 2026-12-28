module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Center.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Bounding the full cost of the prior measurement -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}
variable {s : ℝ}

open Center

theorem top_home (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536) (hl : 7*s ≤ l)
    (e : ℝ) : top r (s^2/4) e ⊆ home r l \ start r l s := by
  intro z hz
  have hx := end_range hr hs hu hz.1.2
  have hp : |z.re| < l*r := by
    linarith only [hx,mul_le_mul_of_nonneg_right hl hr.le,mul_pos hs hr]
  have hd := hz.1.2.1
  have hy : |z.im| < r := hd.1
  exact ⟨⟨⟨⟨by linarith only [hy,hr],abs_lt.mp hp⟩,hz.2⟩,hd⟩,fun hn => hn.2 hz.1.2⟩

theorem top_bound (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536) (hl : 7*s ≤ l)
    (hm : Submodular S) (he : ExteriorMonotone S) (e : ℝ) :
    price S (top r (s^2/4) e) (D r \ prior r (s^2/4) e) (cap r l) ≤
      toll S (patch r l) (start r l s) (home r l) := by
  have hx := window_top r (s^2/4) e
  have hh := (window_D r).sdiff (window_prior r (s^2/4) e)
  have hg := window_cap r l
  have hy := window_home r l
  have ha := window_start r l s
  have hb := window_patch r l
  have hp : top r (s^2/4) e ⊆ D r := fun _ h => h.1.2.1
  rw [toll_eq S (show start r l s ⊆ home r l from sdiff_subset)
    (show home r l ⊆ patch r l from inter_subset_left)]
  refine Step.compare hm he hx (hy.sdiff ha) hh hg ha (hb.sdiff hy)
    (disjoint_sdiff_self_right.mono_left inter_subset_left)
    (disjoint_sdiff_self_right.mono_left hp)
    (disjoint_sdiff_self_right.mono_left sdiff_subset)
    disjoint_sdiff_self_left (disjoint_sdiff_self_right.mono_left sdiff_subset)
    (top_home hr hs hu hl e) ?_ ?_ ?_
  · intro z hz
    by_cases h : z ∈ prior r (s^2/4) e
    · exact Or.inl (Or.inl ⟨h,hz.1.1.2⟩)
    exact Or.inl (Or.inr ⟨hz.1.2,h⟩)
  · exact fun _ hz => ⟨hz.1.2,fun h => hz.2 h.2⟩
  exact fun _ hz => ⟨hz.1.1,fun h => hz.2 ⟨hz.1,h⟩⟩

theorem cost (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536) (hl : 7*s ≤ l)
    (hc : 0 < C) (hd : 0 < d) (hw : d ≤ s*r)
    (h : Jump.BoundTo S C d (r/2)) (hm : StripEntropy S b) (he : ExteriorMonotone S) (e : ℝ) :
    price S (prior r (s^2/4) e) (seam r e ∪ rest r (s^2/4) e) (cap r l) ≤
      (12800*C + 174080*b*d^2)*s := by
  have hx : s^2/4 ≤ 1/8 := by nlinarith only [hs,hu]
  have hp := prior_bound hm.submod hr hx l e
  have hq := (top_bound hr hs hu hl hm.submod he e).trans (Center.cost hr hs hu hl hc hd hw h hm he)
  linarith only [hp,hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
