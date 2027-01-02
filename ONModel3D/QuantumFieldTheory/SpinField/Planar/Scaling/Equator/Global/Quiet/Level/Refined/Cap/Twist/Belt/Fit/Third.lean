module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Packet.Uniform
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Contraction by a third preserves the fourth-power clearance and fits every auxiliary circle in the packet radius range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Fit

open Set Metric Filter
open Refined.Dyadic (Supports)
open scoped Pointwise Topology Classical

variable {a t s C : ℝ} {n : ℕ} {z p : ℂ}
    {N A L : Set ℂ} {K : Finset (ℂ × ℝ)}

def third : ℝ := 1/3

theorem pos : 0 < third := by norm_num [third]
theorem upper : third ≤ 1 := by norm_num [third]

def labels (K : Finset (ℂ × ℝ)) := K.image (fun j => third • j)

theorem family (h : Supports K a 12 n N A L) :
    Clearance.Family (labels K) (third*a) 20 n ∧ ∀ i ∈ labels K, i.2 ≤ 4 := by
  have u := Terminal.supports_scale h pos upper
  have hm : ∀ i ∈ labels K, i.2 ≤ 4 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    change (1/3:ℝ)*j.2 ≤ 4
    linarith only [(h.centers j hj).2]
  exact ⟨⟨u.count,u.inner,fun i hi => (hm i hi).trans (by norm_num),u.gap⟩,hm⟩

theorem shape (h : Packet.Shape K a N A L) (k : Supports K a 12 n N A L) :
    Packet.Shape (labels K) (third*a) (third • N) (third • A) (third • L) := by
  have hh {E F : Set ℂ} (hd : Disjoint E F) : Disjoint (third • E) (third • F) := by
    rw [← preimage_smul_inv₀ pos.ne',← preimage_smul_inv₀ pos.ne']
    exact hd.preimage _
  have u := Terminal.supports_scale k pos upper
  refine ⟨h.base.smul₀ pos.ne',h.first.smul₀ pos.ne',h.last.smul₀ pos.ne',
    h.bound₀.smul₀ _,h.bound₁.smul₀ _,h.bound₂.smul₀ _,hh h.disjoint₁,hh h.disjoint₂,
    (subset_union_left.trans subset_union_left).trans u.covers,
    (subset_union_right.trans subset_union_left).trans u.covers,?_⟩
  rintro _ ⟨z,hz,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [dist_smul₀,Real.norm_of_nonneg pos.le]
  linarith only [mul_le_mul_of_nonneg_left (h.far z hz v hv) pos.le]

theorem ball_eq (p : ℂ) (a : ℝ) :
    third • Metric.ball p (100*a) = Metric.ball (third • p) (100*(third*a)) := by
  rw [smul_ball pos.ne',Real.norm_of_nonneg pos.le,mul_left_comm third 100]

theorem bound (h : ∀ z ∈ A, ‖z‖ ≤ 3) : ∀ z ∈ third • A, ‖z‖ ≤ 1 := by
  rintro _ ⟨z,hz,rfl⟩
  rw [norm_smul,Real.norm_of_nonneg pos.le,third]
  linarith only [h z hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Fit
end
