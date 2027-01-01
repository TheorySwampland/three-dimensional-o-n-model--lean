module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Prefix

/-! Keep the real order of vanishing at a fixed support. Constants are allowed to depend on the entire finite prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order

open Finset
open scoped Classical

open Filter Metric
open scoped Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {k l : ℕ} {f : ℝ → E} {C : ℝ}

def AtLeast (k : ℕ) (f : ℝ → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 0, ‖f t‖ ≤ C * ‖t‖^k

theorem AtLeast.mono (h : AtLeast k f) (hl : l ≤ k) : AtLeast l f := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht ht'
  exact ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (norm_nonneg _) (mem_ball_zero_iff.mp ht').le hl) hC)

theorem AtLeast.congr {g : ℝ → G} (h : AtLeast k f) (h' : ∀ᶠ t : ℝ in 𝓝 0, ‖f t‖ = ‖g t‖) :
    AtLeast k g := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,h'] with t ht he
  exact he ▸ ht

theorem AtLeast.zero (h : ∀ᶠ t : ℝ in 𝓝 0, f t = 0) : AtLeast k f :=
  ⟨0,le_rfl,h.mono fun t ht => by rw [ht,norm_zero,zero_mul]⟩

theorem AtLeast.linear [NormedSpace ℝ E] [NormedSpace ℝ G]
    (h : AtLeast k f) (L : E →L[ℝ] G) :
    AtLeast k (fun t => L (f t)) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨‖L‖ * C,mul_nonneg (norm_nonneg _) hC,h.mono fun t ht => by
    rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))⟩

theorem AtLeast.sum {I : Type} [Fintype I] {v : I → ℝ → E}
    (h : ∀ i, AtLeast k (v i)) : AtLeast k (fun t => ∑ i, v i t) := by
  unfold AtLeast at h
  choose C hC h using h
  refine ⟨∑ i, C i,sum_nonneg fun _ _ => hC _,?_⟩
  filter_upwards [eventually_all.mpr h] with t ht
  rw [sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => ht _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
