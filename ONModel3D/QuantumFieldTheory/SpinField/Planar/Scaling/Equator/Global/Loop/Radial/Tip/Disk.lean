module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Rectangle
public import UniqueCFT.Entropy.Loop.TorquePanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Convert a fixed rectangular observation into a disk and its
exterior. For each finite list of disks the box threshold works for
all subsets and all prior observations simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Tip

open Filter MeasureTheory Finset
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.Half
open Window.Pulse

variable {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {C d r : ℝ} {c z : ℂ}

private theorem inner (h : ‖z - c‖ ≤ r) :
    InRectangle (c.re-r) (c.im-r) (2*r) (2*r) z := by
  have hx := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  have hy := abs_le.mp ((Complex.abs_im_le_norm _).trans h)
  rw [Complex.sub_re] at hx
  rw [Complex.sub_im] at hy
  unfold InRectangle
  exact ⟨by linarith only [hx],by linarith only [hx],by linarith only [hy],by linarith only [hy]⟩

private theorem outer (hr : 0 < r) (h : 2*r ≤ ‖z-c‖) :
    Outside (c.re-r) (c.im-r) (2*r) (2*r) (r/4) z := by
  unfold Outside
  by_contra! hn
  obtain ⟨a,b,e,f⟩ := hn
  have hx : |(z-c).re| ≤ 5*r/4 := by
    rw [Complex.sub_re,abs_le]
    constructor <;> linarith only [a,b]
  have hy : |(z-c).im| ≤ 5*r/4 := by
    rw [Complex.sub_im,abs_le]
    constructor <;> linarith only [e,f]
  have hs := pow_le_pow_left₀ (by positivity) h 2
  have ht := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hu := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [Complex.sq_norm,Complex.normSq_apply] at hs
  rw [sq_abs] at ht hu
  nlinarith only [hs,ht,hu,sq_pos_of_pos hr]

def Ready (A : Finset Sweep.Site) (F : Finset Sweep.Site → Finset Sweep.Site → ℝ)
    (ω : Circle × ℂ) (e : ℝ) (c : ℂ) (r : ℝ) : Prop :=
  ∀ P Q, P ⊆ A → Q ⊆ A →
    (∀ i ∈ P, ‖position ω i - c‖ ≤ r) → (∀ i ∈ Q, 2*r ≤ ‖position ω i - c‖) →
      Budget A F P Q e

theorem ready (hw : Tube.Box.Bound U R ω C d) (c : ℂ) (hr : 0 < r) (hd : d ≤ r/4) :
    ∀ᶠ n in atTop, Ready (U n) (R n) ω (C*9) c r := by
  have ht : 0 < 2*r := by positivity
  filter_upwards [hw.square (c.re-r) (c.im-r) _ _ ht (by positivity) hd] with n hn
  intro P Q hp hq hi ho
  have hs : Disjoint P Q := Finset.disjoint_left.mpr fun i ha hb =>
    (by linarith only [hi i ha,ho i hb,hr])
  refine ⟨hs,fun Z hz => ?_⟩
  rw [show (9:ℝ) = 1 + (2*r)/(r/4) by field_simp; ring]
  exact hn.bound hz (sdiff_subset_sdiff_left _ hp) (sdiff_subset_sdiff_left _ hq)
    (hs.mono sdiff_subset sdiff_subset) (fun i h => inner (hi i (mem_sdiff.mp h).1))
    (fun i h => outer hr (ho i (mem_sdiff.mp h).1))

theorem prepared (hw : Tube.Box.Bound U R ω C d) (J : Finset Disk) :
    ∀ᶠ n in atTop, ∀ z ∈ J, max 1 (4*d) ≤ z.2 →
      Ready (U n) (R n) ω (C*9) z.1 z.2 ∧ Ready (U n) (R n) ω (C*9) z.1 (2*z.2) := by
  refine (eventually_all_finset J).mpr fun z _ => ?_
  by_cases h : max 1 (4*d) ≤ z.2
  · obtain ⟨ha,hb⟩ := max_le_iff.mp h
    have hp := zero_lt_one.trans_le ha
    exact ((ready hw z.1 hp (by linarith only [hb])).and
      (ready hw z.1 (mul_pos two_pos hp) (by linarith only [hb,hp]))).mono fun _ h _ => h
  exact .of_forall fun _ hn => (h hn).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Tip
end
