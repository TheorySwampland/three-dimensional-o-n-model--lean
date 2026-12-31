module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The supporting wing can be added in increasing polar angle between its two contacts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric Real
open Bow.Fan (Chart Rim Wide Sweep)
open Latitude (widths belt)
open scoped ComplexConjugate

variable {g : Chart} {r b β θ : ℝ}
    {C h U : ℝ} {z : ℂ} {X Y : ℝ → Set ℂ}

open Bow.Fan (reach side direction)
open scoped RealInnerProductSpace


variable {φ s t : ℝ}

def localPoint (g : Chart) (r : ℝ) (z : ℂ) := (z - g.center r) * conj (ray g r)

def bearing (g : Chart) (r : ℝ) (z : ℂ) := (localPoint g r z).arg

def half (g : Chart) (r t : ℝ) :=
  {z : ℂ | 0 < sin t * (localPoint g r z).re - cos t * (localPoint g r z).im}

def stage (g : Chart) (r b U t : ℝ) :=
  first g r b U ∪ (last g r b U ∩ half g r t)

theorem ordinate_eq (g : Chart) (r : ℝ) (z : ℂ) :
    ordinate g r z = (localPoint g r z).im := by
  rw [ordinate,normal_eq,real_inner_eq_re_inner ℂ,RCLike.inner_apply,RCLike.re_eq_complex_re]
  simp only [localPoint,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem bearing_mem (hz : 0 < ordinate g r z) : bearing g r z ∈ Ioo 0 π := by
  rw [ordinate_eq] at hz
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun he => ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩
  have hi := Complex.norm_mul_sin_arg (localPoint g r z)
  unfold bearing at he
  rw [← he,sin_zero,mul_zero] at hi
  exact hz.ne hi

theorem half_mem (hz : 0 < ordinate g r z) (ht : t ∈ Icc 0 π) :
    z ∈ half g r t ↔ bearing g r z < t := by
  have he := bearing_mem hz
  have hn : 0 < ‖localPoint g r z‖ := norm_pos_iff.mpr fun h => by
    rw [ordinate_eq,h,Complex.zero_im] at hz
    exact (lt_irrefl _ hz)
  have hh : sin t * (localPoint g r z).re - cos t * (localPoint g r z).im =
      ‖localPoint g r z‖ * sin (t-bearing g r z) := by
    rw [bearing,sin_sub,mul_sub,mul_left_comm _ (sin t),
      mul_left_comm _ (cos t),Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  change 0 < sin t * (localPoint g r z).re - cos t * (localPoint g r z).im ↔ _
  rw [hh,mul_pos_iff_of_pos_left hn]
  constructor
  · intro h₁
    by_contra! h₂
    have h₃ := sin_nonneg_of_mem_Icc
      (show bearing g r z-t ∈ Icc 0 π from ⟨sub_nonneg.mpr h₂,
        by linarith only [he.2,ht.1]⟩)
    rw [← neg_sub,sin_neg] at h₃
    linarith only [h₁,h₃]
  exact fun hi => sin_pos_of_pos_of_lt_pi (sub_pos.mpr hi) (by linarith only [he.1,ht.2])

theorem active (v : Sites g r) (hb : 0 < b)
    (hz : z ∈ last g r b U \ first g r b U) : 0 < ordinate g r z := by
  have h₁ : z ∉ K g r (-b) := fun h => hz.2 ⟨h,hz.1⟩
  rw [mem_K v.pos v.start,not_lt] at h₁
  by_contra! h
  have hn := mul_nonpos_of_nonneg_of_nonpos hb.le h
  rcases hz.1 with hi|hi
  · linarith only [h₁,(mem_K v.pos v.start).mp hi,hn]
  linarith only [h₁,(mem_disk v.pos).mp hi.1,hn]

theorem stage_first (v : Sites g r) (hb : 0 < b) (U : ℝ) :
    stage g r b U 0 = first g r b U := by
  refine Subset.antisymm (union_subset Subset.rfl ?_) subset_union_left
  intro z hz
  by_contra h
  have hy := active v hb (show z ∈ last g r b U \ first g r b U from ⟨hz.1,h⟩)
  exact (bearing_mem hy).1.not_gt ((half_mem hy ⟨le_rfl,pi_pos.le⟩).mp hz.2)

theorem stage_sub (g : Chart) (r b U t : ℝ) : stage g r b U t ⊆ last g r b U :=
  union_subset inter_subset_right inter_subset_left

theorem stage_last (v : Sites g r) (hb : 0 < b) (U : ℝ) :
    stage g r b U π = last g r b U := by
  refine Subset.antisymm (stage_sub ..) ?_
  intro z hz
  by_cases h : z ∈ first g r b U
  · exact .inl h
  have hy := active v hb (show z ∈ last g r b U \ first g r b U from ⟨hz,h⟩)
  exact .inr ⟨hz,(half_mem hy ⟨pi_pos.le,le_rfl⟩).mpr (bearing_mem hy).2⟩

theorem stage_mono (v : Sites g r) (hb : 0 < b) (U : ℝ) :
    MonotoneOn (stage g r b U) (Icc 0 π) := by
  intro s hs t ht hst z hz
  by_cases h : z ∈ first g r b U
  · exact .inl h
  obtain ⟨hz,hh⟩ := hz.resolve_left h
  have hy := active v hb (show z ∈ last g r b U \ first g r b U from ⟨hz,h⟩)
  exact .inr ⟨hz,(half_mem hy ht).mpr (((half_mem hy hs).mp hh).trans_le hst)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
