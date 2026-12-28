module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Apron.Layer
import Mathlib.Tactic.Linarith

/-! # The exact conditioning region at the next width

In the smaller rectangle all earlier additions are outside.
Only the most recent rectangular cell changes the height of the
conditioning region, on one side of the rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

variable {N L a c u : ℝ} {J Y : Set ℂ}

def roof (a c s : ℝ) := if s < a then 0 else c

structure Fit (N a c : ℝ) (J Y : Set ℂ) : Prop where
  input : Sweep.Window J
  output : Sweep.Window Y
  height : c ∈ Icc 0 (4*gap N a)
  cut : ∀ z ∈ court a, z ∈ J ↔ z.im < roof a c (-z.re)
  away : Disjoint Y (court a)

theorem mem_tube (hr : N ≤ r) (hN : 0 < N) (hL : 0 < L) (hl : L/N ≤ 1/1024)
    (hz : z ∈ court L) : z ∈ tube' r L ↔ z.im < 0 := by
  have h := (div_le_iff₀ hN).mp hl
  obtain ⟨hx,hx',hy⟩ := hz
  have hm := (abs_lt.mp hy).1
  unfold tube'
  simp only [mem_ofPred_eq,Sweep.mem_tube,Complex.add_im,Complex.add_re,
    Complex.mul_I_im,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]
  constructor
  · intro hz
    linarith only [(abs_lt.mp hz.1).2]
  intro hz
  have hh : |z.im + r| < r := abs_lt.mpr
    ⟨by linarith only [hm,h,hr,hL],by linarith only [hz]⟩
  have hc := chord_pos hh
  exact ⟨hh,by linarith only [hc,hx',hL],by linarith only [hc,hx]⟩

theorem initial {r₁ r₂ : ℝ} (hN : 0 < N) (hL : 0 < L) (hl : L/N ≤ 1/1024)
    (hr₁ : N ≤ r₁) (hr₂ : N ≤ r₂) :
    Fit N L 0 (tube' r₁ L) (tube' r₂ L \ tube' r₁ L) where
  input := window_tube' ..
  output := (window_tube' ..).sdiff (window_tube' ..)
  height := ⟨le_rfl,mul_nonneg (by norm_num) (gap_pos hN hL).le⟩
  cut z hz := by simpa [roof] using mem_tube hr₁ hN hL hl hz
  away := disjoint_left.mpr fun _ h hz =>
    h.2 ((mem_tube hr₁ hN hL hl hz).mpr ((mem_tube hr₂ hN hL hl hz).mp h.1))

theorem court_half (ha : 0 < a) : court (a/2) ⊆ court a := by
  rintro z ⟨hx,hx',hy⟩
  exact ⟨hx,by linarith only [hx',ha],by linarith only [hy,ha]⟩

theorem Fit.next (h : Fit N a c J Y) (hN : 0 < N) (ha : 0 < a) :
    Fit N (a/2) (gap N a) (J ∪ cell N a) Y where
  input := h.input.union (window_cell ..)
  output := h.output
  height := ⟨(gap_pos hN ha).le,by unfold gap; exact le_of_eq (by ring)⟩
  cut z hz := by
    have hx : -z.re < a := by linarith only [hz.2.1,ha]
    rw [Set.mem_union,h.cut z (court_half ha hz),roof,ite_eq_left hx,roof]
    change z.im < 0 ∨ (a/2 ≤ -z.re ∧ -z.re < a ∧ 0 ≤ z.im ∧ z.im < gap N a) ↔ _
    have hp := gap_pos hN ha
    split_ifs <;> grind
  away := h.away.mono_right (court_half ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron
end
