module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Leg.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A horizontal board at the top of the conditioning disk -/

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
variable {s t : ℝ} {j : Side}

namespace Center

def patch (r l : ℝ) := strip (2*r) (-(l*r)) (l*r) ∩ {z | 0 < z.im}

def home (r l : ℝ) := patch r l ∩ D r

def start (r l s : ℝ) := home r l \ ends r (s^2/4)

def board (r s : ℝ) : Frame :=
  ⟨.east, .north, 0, r-32*s^2*r, 8/5*s*r, 128*s^2*r, fun _ => 0⟩

def first (r l s : ℝ) :=
  (start r l s \ (board r s).zone) ∪ ((board r s).zone \ (board r s).upper)

theorem test (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536) :
    Jump.Test (board r s) := by
  refine ⟨by simp only [board]; positivity,by simp only [board]; positivity,?_,
    0,by rw [abs_zero]; simp only [board]; positivity,fun x => ?_⟩
  · simp only [board]
    linarith only [mul_le_mul_of_nonneg_right hu (mul_pos hs hr).le,mul_pos hs hr]
  exact (ite_self _).symm

theorem window_patch (r l : ℝ) : Sweep.Window (patch r l) :=
  ⟨(window_strip ..).measurable.inter
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet,
    (window_strip ..).bounded.subset inter_subset_left⟩

theorem window_home (r l : ℝ) : Sweep.Window (home r l) :=
  (window_patch ..).inter (window_D ..)

theorem window_start (r l s : ℝ) : Sweep.Window (start r l s) :=
  (window_home ..).sdiff (window_ends ..)

theorem window_first (r l s : ℝ) : Sweep.Window (first r l s) := by
  have hf : Measurable (board r s).graph := measurable_const
  exact ((window_start ..).sdiff (Frame.window_zone _)).union
    ((Frame.window_zone _).sdiff (Frame.window_upper _ hf))

theorem near_iff : z ∈ (board r s).zone ↔
    |z.re| < 16/5*s*r ∧ |z.im-(r-32*s^2*r)| < 64/5*s*r := by
  simp only [Frame.zone,Frame.x,Frame.y,board,along,rise,mem_ofPred_eq,sub_zero]
  constructor <;> intro h <;> constructor <;> linarith only [h]

theorem near (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536) (hl : 7*s ≤ l)
    (hz : z ∈ (board r s).zone) : z ∈ patch r l := by
  obtain ⟨hx,hy⟩ := near_iff.mp hz
  have h₀ := mul_pos hs hr
  have h₁ := mul_le_mul_of_nonneg_right hu hr.le
  have h₂ := mul_le_mul_of_nonneg_right hu h₀.le
  have h₃ := mul_le_mul_of_nonneg_right hl hr.le
  have h₄ := mul_pos (sq_pos_of_pos hs) hr
  rw [abs_lt] at hx hy
  refine ⟨⟨abs_lt.mpr ⟨?_,?_⟩,?_,?_⟩,show 0 < z.im from ?_⟩ <;>
    linarith only [hx,hy,h₀,h₁,h₂,h₃,h₄,hr]

theorem first_in_patch (hr : 0 < r) (hs : 0 < s) (hu : s ≤ 1/65536)
    (hl : 7*s ≤ l) : first r l s ⊆ patch r l := by
  rintro z (hz|hz)
  · exact hz.1.1.1
  exact near hr hs hu hl hz.1

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
