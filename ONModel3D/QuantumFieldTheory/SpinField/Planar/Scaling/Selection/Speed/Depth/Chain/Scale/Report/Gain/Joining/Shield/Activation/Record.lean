module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Velocity

/-! Track the set and values of active letters independently of the
region occupied by a graph. The costs and the width change depend
only on the graph and the number of possible activations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}

def grade (m : W → ℕ) (l : ℕ) : Submodule ℝ (N W) where
  carrier := {μ | ∀ f : Table.Map W, (∀ w, m w ≤ l → f w = 0) → N.eval W μ f = 0}
  zero_mem' := by intro f _; rw [map_zero,_root_.zero_apply]
  add_mem' := by
    intro μ ν hm hn f hf
    rw [map_add,_root_.add_apply,hm f hf,hn f hf,add_zero]
  smul_mem' := by
    intro a μ hm f hf
    rw [map_smul,_root_.smul_apply,hm f hf,smul_zero]

theorem graded {m : W → ℕ} {μ : N W} (hm : μ ∈ grade m l)
    {f : Table.Map W} (hb : 0 ≤ B) (hf : ∀ w, m w ≤ l → |f w| ≤ B) :
    |N.eval W μ f| ≤ B * ‖μ‖ := by
  let v := fun w => max (-B) (min B (f w))
  have hv : Measurable v := measurable_const.max (measurable_const.min (Table.measurable f))
  have h : ∀ w, ‖v w‖ ≤ B := fun w => by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (neg_nonpos.mpr hb |>.trans hb) (min_le_left _ _)⟩
  let g := Table.ofBound v hv B h
  have hg : ‖g‖ ≤ B := (Table.norm_le hb).mpr h
  have he : N.eval W μ f = N.eval W μ g := by
    rw [← sub_eq_zero,← map_sub]
    apply hm
    intro w hw
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hf w hw)
    change f w - max (-B) (min B (f w)) = 0
    rw [min_eq_right h₂,max_eq_right h₁,sub_self]
  rw [he,← Real.norm_eq_abs,mul_comm]
  exact (N.norm_pair μ g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))

structure Record (F : Frame κ) (W : Type) [MeasurableSpace W] (η θ : Wide)
    (B : ℝ) (X : Finset Site) where
  graph : W → Flow.Family
  measured : Measurable graph
  used : W → ℕ
  run : Wide → ℕ → W → N W
  one : 1 ≤ B
  room : η.val < θ.val
  test : ∀ a i f, Measurable fun w => N.eval W (run a i w) f
  support : ∀ a i w, run a i w ∈ grade used (used w + 1)
  cost : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
    ‖run a i w‖ ≤ (X.card + Slot.size F (graph w)) * B^(i+1)

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
