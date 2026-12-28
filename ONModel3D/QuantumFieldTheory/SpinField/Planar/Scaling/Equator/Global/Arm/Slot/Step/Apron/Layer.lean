module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Apron.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rectangular majorants at successive half widths

Only the outer half of the quadratic strip is thickened.
The inner half is retained for the next step. The entire remaining
strip has a cubic area bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

variable {N L a c u : ℝ} {J Y : Set ℂ}

def gap (N a : ℝ) := 40*a^2/N

def cell (N a : ℝ) := {z : ℂ | a/2 ≤ -z.re ∧ -z.re < a ∧
    0 ≤ z.im ∧ z.im < gap N a}

def court (a : ℝ) := {z : ℂ | 0 < -z.re ∧ -z.re < 3*a/2 ∧ |z.im| < 3*a}

theorem gap_pos (hN : 0 < N) (ha : 0 < a) : 0 < gap N a := by
  unfold gap
  positivity

theorem window_cell (N a : ℝ) : Sweep.Window (cell N a) := by
  have hx := Complex.continuous_re.neg.measurable
  have hy := Complex.continuous_im.measurable
  refine ⟨(measurableSet_le measurable_const hx).inter ((measurableSet_lt hx measurable_const
    ).inter ((measurableSet_le measurable_const hy).inter
    (measurableSet_lt hy measurable_const))),
    isBounded_iff_forall_norm_le.mpr ⟨a + gap N a,?_⟩⟩
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  rw [abs_of_nonneg h₃]
  exact h₄.le

theorem height_lt (hN : 0 < N) (ha : 0 < a) (hz : z ∈ W N a) : z.im < gap N a := by
  obtain ⟨hx,hx',_,hy⟩ := hz
  have hs : z.re^2 ≤ a^2 := by
    rw [←sq_abs,abs_of_neg hx']
    exact pow_le_pow_left₀ (neg_nonneg.mpr hx'.le) (by linarith only [hx]) _
  refine hy.trans_lt ?_
  rw [gap,div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hN]
  linarith only [hs,sq_pos_of_pos ha]

theorem split_W (hN : 0 < N) (ha : 0 < a) :
    W N a ⊆ cell N a ∪ W N (a/2) := by
  intro z hz
  rcases le_or_gt (a/2) (-z.re) with h|h
  · exact Or.inl ⟨h,by linarith only [hz.1],hz.2.2.1,height_lt hN ha hz⟩
  exact Or.inr ⟨by linarith only [h],hz.2⟩

theorem W_area (hN : 0 < N) (ha : 0 < a) :
    volume.real (W N a) ≤ 80*a^2*(a/N) := by
  have h : W N a ⊆ strip (gap N a) (-a) 0 := by
    intro z hz
    exact ⟨by rw [abs_of_nonneg hz.2.2.1]; exact height_lt hN ha hz,hz.1,hz.2.1⟩
  refine (measureReal_mono h (window_strip ..).bounded.measure_lt_top.ne).trans_eq ?_
  rw [strip_area (gap_pos hN ha).le (neg_nonpos.mpr ha.le),gap]
  ring

theorem gap_le (hN : 0 < N) (ha : 0 < a) (hl : a/N ≤ 1/1024) :
    gap N a ≤ a/24 := by
  rw [gap,div_le_iff₀ hN]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hN).mp hl) ha.le,
    sq_nonneg a]

theorem cell_subset (hN : 0 < N) (ha : 0 < a) (hl : a/N ≤ 1/1024) :
    cell N a ⊆ court a := by
  rintro z ⟨hx,hx',hy,hy'⟩
  exact ⟨(half_pos ha).trans_le hx,by linarith only [hx',ha],
    by rw [abs_of_nonneg hy]; linarith only [hy',gap_le hN ha hl,ha]⟩

theorem W_subset (hN : 0 < N) (ha : 0 < a) (hl : a/N ≤ 1/1024) :
    W N a ⊆ court a := by
  intro z hz
  exact ⟨neg_pos.mpr hz.2.1,by linarith only [hz.1,ha],
    by rw [abs_of_nonneg hz.2.2.1]; linarith only [height_lt hN ha hz,gap_le hN ha hl,ha]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Apron
end
