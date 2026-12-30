module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Limit
import Mathlib.Tactic.Ring

/-! A block step preserves the error and both exponents in the separated
test estimate. The outer radius scales without an additive loss. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference Carrier Reflect Reflect.Readout
open StatisticalMechanics (mem_move)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {A : Type} [Fintype A] {b r t : ℕ} {K : Channel b A}
    {z : Site} {V : Finset Site}

theorem inside (hc : Meet.Mixing.Interior K) (hb : 0 < b) (r : ℕ) :
    K.support (box r) ⊆ box (b*(r+1)-1) := by
  intro i hi
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact hc.inner hb hx ⟨j,hj⟩

theorem inside_move (hc : Meet.Mixing.Interior K) (hb : 0 < b) (z : Site) (r : ℕ) :
    K.support (StatisticalMechanics.move z (box r)) ⊆ StatisticalMechanics.move (b • z) (box (b*(r+1)-1)) := by
  intro i hi
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  change b • (z + y) + j ∈ _
  rw [smul_add,add_assoc,mem_move]
  exact hc.inner hb hy ⟨j,hj⟩

theorem outside_move (hc : Meet.Mixing.Interior K) (hv : Disjoint V (StatisticalMechanics.move z (box t))) :
    Disjoint (K.support V) (StatisticalMechanics.move (b • z) (box (b*t))) := by
  refine disjoint_left.mpr fun i hi he => ?_
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have hne : x-z ∉ box t := by
    intro h'
    apply disjoint_left.mp hv hx
    simpa only [add_sub_cancel] using (mem_move z (x-z)).mpr h'
  apply hc.outer hne ⟨j,hj⟩
  rw [← mem_move (b • z),← add_assoc,← smul_add,add_sub_cancel]
  exact he

theorem contained {d c : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hc : 0 < c)
    (hr : (r:ℝ)+1 ≤ d^c*t) (hv : Disjoint V (StatisticalMechanics.move z (box t))) :
    Disjoint (StatisticalMechanics.move z (box r)) V := by
  have ht : d^c * (t:ℝ) ≤ t :=
    mul_le_of_le_one_left (Nat.cast_nonneg t) (Real.rpow_le_one hd.le hu hc.le)
  have hs : r+1 ≤ t := by exact_mod_cast hr.trans ht
  have hm : Monotone box :=
    monotone_nat_of_le_succ StatisticalMechanics.PhaseDiagram.Pressure.box_succ
  exact hv.symm.mono_left (map_subset_map.mpr (hm (Nat.le_of_succ_le hs)))

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p : Letters A} {d c J : ℝ}

theorem separated_push (h : Separated p d c J) (hc : Meet.Mixing.Interior K) (hb : 0 < b) :
    Separated (K.push p) d c J := by
  refine ⟨h.pos,h.small,h.gap,h.power,?_⟩
  intro z r t V f g hf hg hv hr
  have h₁ := (support K hf).extend (inside_move hc hb z r)
  have h₂ := support K hg
  have h₃ : (((b*(r+1)-1:ℕ):ℝ)+1) ≤ d^c*((b*t:ℕ):ℝ) := by
    rw [Nat.cast_sub (Nat.mul_pos hb (Nat.succ_pos r))]
    push_cast
    rw [sub_add_cancel,mul_left_comm (d^c) (b:ℝ)]
    exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg b)
  rw [Channel.push,Joining.pair K.sensor p hf hg (contained h.pos h.small h.gap hr hv),
    ← value_mean K.sensor hf,← value_mean K.sensor hg]
  exact h.test (z := b • z) (r := b*(r+1)-1) (t := b*t) h₁ h₂ (outside_move hc hv) h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
