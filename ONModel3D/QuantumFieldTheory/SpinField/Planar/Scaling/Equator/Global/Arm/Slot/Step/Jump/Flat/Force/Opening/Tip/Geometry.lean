module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Opening.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Tip.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A diagonal cut with angle bounded away from zero

The end sites are fixed at the left and top walls. The cut is a
variable-width neighborhood of their joining segment, tapering in
proportion to distance to the nearer endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening.Tip

open MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)

open Set
variable {z w : ℂ} {r : ℝ}

def region (r : ℝ) := square r ∪ base r

def outerBox (r : ℝ) := {z : ℂ | -2*r < z.re ∧ z.re < r ∧ -2*r < z.im ∧ z.im < 2*r}

def distance (r : ℝ) (z : ℂ) := min (|z.re| + |z.im + 3*r/2|) (|z.re-r/2| + |z.im|)

def height (r : ℝ) (z : ℂ) := 3*z.re - z.im - 3*r/2

def retainedSide (r : ℝ) := square r ∪ (base r ∩ {z | height r z ≤ -distance r z/8})

def middle (r : ℝ) := base r ∩ {z | |height r z| < distance r z/8}

theorem window_region (r : ℝ) : Sweep.Window (region r) :=
  (window_square r).union (window_base r)

theorem window_outerBox (r : ℝ) : Sweep.Window (outerBox r) := by
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
      (isOpen_lt Complex.continuous_im continuous_const).measurableSet)),?_⟩
  refine (window_room (2*r) (2*r)).bounded.subset ?_
  rintro z ⟨hx,hy,hz,hw⟩
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,hw⟩⟩

theorem reference (hr : 0 < r) (hz : z ∈ region r) : z ∈ outerBox r := by
  rcases hz with ⟨h₁,h₂,h₃,h₄⟩|⟨h₁,h₂,h₃,h₄⟩ <;>
    exact ⟨by linarith,h₂.trans_le (by linarith),by linarith,by linarith⟩

theorem small (hr : 0 < r) (hz : z ∈ region r) : distance r z ≤ 3*r := by
  refine (min_le_left _ _).trans ?_
  have h₁ : |z.re| ≤ r := abs_le.mpr (by
    rcases hz with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩ <;> constructor <;> linarith)
  have h₂ : |z.im+3*r/2| ≤ 2*r := abs_le.mpr (by
    rcases hz with ⟨_,_,h₃,h₄⟩|⟨_,_,h₃,h₄⟩ <;> constructor <;> linarith)
  linarith only [h₁,h₂]

theorem nonneg (r : ℝ) (z : ℂ) : 0 ≤ distance r z :=
  le_min (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem nearby (r : ℝ) (z : ℂ) :
    ∃ t ∈ ({Complex.mk 0 (-3*r/2),Complex.mk (r/2) 0} : Finset ℂ), ‖z-t‖ ≤ distance r z := by
  unfold distance
  rcases le_total (|z.re| + |z.im + 3*r/2|) (|z.re-r/2| + |z.im|) with h|h
  · refine ⟨_,Finset.mem_insert_self _ _,?_⟩
    simpa only [Complex.sub_re,Complex.sub_im,sub_zero,sub_neg_eq_add,
      show -3*r/2 = -(3*r/2) by ring,min_eq_left h] using
      Complex.norm_le_abs_re_add_abs_im (z-Complex.mk 0 (-3*r/2))
  refine ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),?_⟩
  simpa only [Complex.sub_re,Complex.sub_im,sub_zero,min_eq_right h] using
    Complex.norm_le_abs_re_add_abs_im (z-Complex.mk (r/2) 0)

theorem coordinates (z w : ℂ) :
    -‖z-w‖ ≤ z.re - w.re ∧ z.re - w.re ≤ ‖z-w‖ ∧
    -‖z-w‖ ≤ z.im - w.im ∧ z.im - w.im ≤ ‖z-w‖ :=
  ⟨(abs_le.mp (Complex.abs_re_le_norm (z-w))).1,(abs_le.mp (Complex.abs_re_le_norm (z-w))).2,
    abs_le.mp (Complex.abs_im_le_norm (z-w))⟩

theorem low (hr : 0 < r) (hz : z ∈ retainedSide r) : height r z ≤ -distance r z/8 := by
  rcases hz with hz|hz
  · unfold height
    linarith only [hr,hz.2.1,hz.2.2.1,small hr (Or.inl hz)]
  exact hz.2

theorem far (hr : 0 < r) (hz : z ∈ retainedSide r)
    (hw : w ∈ region r \ (retainedSide r ∪ middle r) ∪ (outerBox r)ᶜ) :
    distance r z ≤ 64 * ‖z-w‖ := by
  have ht := low hr hz
  have hd := nonneg r z
  have hb : z ∈ region r := hz.elim Or.inl fun h => Or.inr h.1
  have hm := small hr hb
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coordinates z w
  rcases hw with ⟨hw,hq⟩|hw
  · have hw' : w ∈ base r := hw.resolve_left fun hh => hq (.inl (.inl hh))
    have hp : 0 ≤ height r w := by
      have hx : ¬ height r w ≤ -distance r w/8 := fun h => hq (.inl (.inr ⟨hw',h⟩))
      have hy : ¬ |height r w| < distance r w/8 := fun h => hq (.inr ⟨hw',h⟩)
      by_contra! h
      rw [abs_of_neg h] at hy
      linarith only [hx,hy]
    unfold height at hp ht
    linarith only [ht,hp,h₁,h₄,hd]
  have hpos := norm_nonneg (z-w)
  have hx : -r ≤ z.re ∧ z.re ≤ r/2 ∧ -3*r/2 ≤ z.im ∧ z.im ≤ 0 := by
    rcases hb with ⟨hd',ha,hb,hc⟩|⟨ha,_,_,hc⟩
    · exact ⟨hd'.le,by linarith only [ha,hr],by linarith only [hb,hr],hc.le⟩
    unfold height at ht
    refine ⟨?_,?_,?_,hc⟩ <;> linarith only [ha,hc,ht,hd,hr]
  by_contra! h
  exact hw ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem inside (hr : 0 < r) (hz : z ∈ middle r) (hw : w ∉ region r) :
    distance r z ≤ 64 * ‖z-w‖ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coordinates z w
  have h₅ : distance r z ≤ |z.re|+|z.im+3*r/2| := min_le_left _ _
  have h₆ : distance r z ≤ |z.re-r/2|+|z.im| := min_le_right _ _
  obtain ⟨hx,_,_,hy⟩ := hz.1
  obtain ⟨hl,hu⟩ := abs_lt.mp (show |height r z| < distance r z / 8 from hz.2)
  rw [abs_of_nonneg hx] at h₅
  rw [abs_of_nonpos hy] at h₆
  have ht := small hr (.inr hz.1)
  have ha := norm_nonneg (z-w)
  unfold height at hl hu
  have hv : -‖z-w‖ ≤ w.re - z.re := by linarith only [h₂]
  have hp := abs_le.mpr (show -(3*z.re+distance r z/8) ≤ z.im+3*r/2 ∧ z.im+3*r/2 ≤ 3*z.re+distance r z/8 from
    ⟨by linarith only [hx,hu],by linarith only [hl]⟩)
  by_contra! h
  apply hw
  refine Or.inr ⟨?_,?_,?_,?_⟩
  · linarith only [h₅,hp,hv,h,hx,ha]
  · linarith only [ht,hu,hy,h₁,hr,h]
  · linarith only [hu,hx,ht,h₄,hr,h]
  have hq : |z.re-r/2| ≤ (-z.im + distance r z/8)/3 := by
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu,hy]⟩
  linarith only [h₆,hq,h,h₃,hy,ha]

theorem frame {r : ℝ} (hr : 0 < r) :
    Panel.Frame 64 r (square r) (region r) (outerBox r) := by
  classical
  let T : Finset ℂ := {Complex.mk 0 (-3*r/2),Complex.mk (r/2) 0}
  have hc : T.card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  have hm : retainedSide r ⊆ region r := fun _ hz => hz.elim Or.inl fun h => Or.inr h.1
  refine ⟨window_square r,window_region r,window_outerBox r,Set.subset_union_left,
    fun _ hz => reference hr hz,retainedSide r,middle r,Set.subset_union_left,hm,
    fun _ hz => Or.inr hz.1,Set.disjoint_left.mpr ?_,⟨T,hc,?_⟩,⟨T,hc,?_⟩⟩
  · intro z hz hh
    have hl := (abs_lt.mp (show |height r z| < distance r z/8 from hh.2)).1
    linarith only [low hr hz,hl]
  · intro z hz
    obtain ⟨t,ht,hd⟩ := nearby r z
    exact ⟨t,ht,hd.trans ((small hr (hm hz)).trans (by linarith only [hr])),
      fun _ hw => hd.trans (far hr hz hw)⟩
  intro z hz
  obtain ⟨t,ht,hd⟩ := nearby r z
  exact ⟨t,ht,hd.trans ((small hr (.inr hz.1)).trans (by linarith only [hr])),
    fun _ hw => hd.trans (inside hr hz hw)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force.Opening.Tip
end
