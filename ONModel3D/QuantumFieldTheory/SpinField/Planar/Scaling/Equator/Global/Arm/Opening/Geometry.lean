module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Average
import Mathlib.Tactic.Linarith

/-! # Two separated pieces of a slit through the conditioning disk -/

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

theorem disk : z ∈ D r ↔ ‖z‖ < r := by
  simp only [D,tube_singleton,Complex.ofReal_zero,Metric.mem_ball,dist_zero_right]

def ends (r a : ℝ) := D r ∩ {z | r - a*r < |z.im|}

def prior (r a e : ℝ) := keep r e ∩ ends r a
def rest (r a e : ℝ) := keep r e \ prior r a e
def lip (r a e : ℝ) := seam r e ∩ ends r (a/2)
def core (r a e : ℝ) := seam r e \ lip r a e

theorem window_ends (r a : ℝ) : Sweep.Window (ends r a) :=
  ⟨(window_D r).measurable.inter
    (isOpen_lt continuous_const Complex.continuous_im.abs).measurableSet,
    (window_D r).bounded.subset inter_subset_left⟩

theorem window_prior (r a e : ℝ) : Sweep.Window (prior r a e) :=
  (window_keep ..).inter (window_ends ..)

theorem window_rest (r a e : ℝ) : Sweep.Window (rest r a e) :=
  (window_keep ..).sdiff (window_prior ..)

theorem window_lip (r a e : ℝ) : Sweep.Window (lip r a e) :=
  (window_seam ..).inter (window_ends ..)

theorem window_core (r a e : ℝ) : Sweep.Window (core r a e) :=
  (window_seam ..).sdiff (window_lip ..)

theorem cover (r a e : ℝ) : lip r a e ∪ core r a e = seam r e :=
  by unfold core lip; grind

theorem retain (r a e : ℝ) : rest r a e ∪ prior r a e = keep r e :=
  sdiff_union_of_subset inter_subset_left

theorem complete (r a e : ℝ) : seam r e ∪ rest r a e ∪ prior r a e = D r := by
  rw [union_assoc,retain,union_comm,keep_seam]

theorem inner_lip {w : ℂ} (hr : 0 < r) (ha : a ≤ l) (hl : l ≤ 1/2) (he : e ≤ a/8)
    (hz : z ∈ lip r a e) (hw : w ∉ prior r a e ∪ (seam r e ∪ cap r l)) :
    a/8*r ≤ ‖z-w‖ := by
  by_contra! h
  have hm := mul_le_mul_of_nonneg_right he hr.le
  have hl' := mul_le_mul_of_nonneg_right ha hr.le
  have hu := mul_le_mul_of_nonneg_right hl hr.le
  have hx := abs_lt.mp ((Complex.abs_re_le_norm (z-w)).trans_lt h)
  rw [Complex.sub_re] at hx
  have hy := abs_lt.mp ((Complex.abs_im_le_norm (z-w)).trans_lt h)
  rw [Complex.sub_im] at hy
  obtain ⟨hd,h₁,h₂⟩ := mem_seam.mp hz.1
  have h₃ : |z.im| < r := hd.1
  have h₄ : r-a/2*r < |z.im| := hz.2.2
  have hs : w ∈ strip (2*r) (-(l*r)) (l*r) := by
    rw [mem_strip,abs_lt]
    rw [abs_lt] at h₃
    exact ⟨by constructor <;> linarith only [h₃,hy,hl',hu,hr],
      by linarith only [h₁,hx,hm,hl',h,norm_nonneg (z-w)],
      by linarith only [h₂,hx,hm,hl',h,norm_nonneg (z-w)]⟩
  have hw' : w ∈ D r := by
    by_contra hd'
    exact hw (Or.inr (Or.inr ⟨hs,hd'⟩))
  have hp : w ∈ keep r e :=
    Classical.byContradiction fun hk => hw (Or.inr (Or.inl ⟨hw',hk⟩))
  refine hw (Or.inl ⟨hp,hw',?_⟩)
  change r-a*r < |w.im|
  rcases lt_abs.mp h₄ with h₄|h₄
  · linarith only [hy,h₄,le_abs_self w.im,h,norm_nonneg (z-w)]
  linarith only [hy,h₄,neg_le_abs w.im,h,norm_nonneg (z-w)]

theorem inner_core {w : ℂ} (hr : 0 < r) (he : e ≤ a/8) (hz : z ∈ core r a e)
    (hw : w ∉ prior r a e ∪ (seam r e ∪ rest r a e)) :
    a/8*r ≤ ‖z-w‖ := by
  by_contra! h
  obtain ⟨hd,h₁,h₂⟩ := mem_seam.mp hz.1
  have hy : |z.im| ≤ r - a/2*r := not_lt.mp fun h' => hz.2 ⟨hz.1,hd,h'⟩
  have hx : |z.re| < e*r := abs_lt.mpr ⟨h₁,h₂⟩
  rw [union_comm,complete,disk] at hw
  linarith only [not_lt.mp hw, norm_sub_norm_le w z, norm_sub_rev z w,
    Complex.norm_le_abs_re_add_abs_im z,hx,hy,h,norm_nonneg (z-w),
    mul_le_mul_of_nonneg_right he hr.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
