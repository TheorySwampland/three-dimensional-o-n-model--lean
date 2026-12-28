module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Strip.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Free

/-! Both sides of a moving rectangle have bounded white panels in a
strip at a positive fraction of the scale. The panels are measured
in a common physical unit of susceptibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Fit

open MeasureTheory Finset StatisticalMechanics Filter
open Critical NonGaussian Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {ν : Ramp.Channel.State} {ε : ℝ}

theorem choose (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) (hε : 0 < ε) :
    ∃ (m : ℕ) (H : ℝ), 1 ≤ m ∧ 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (a : Spacing) (e : Site × Site), Layer.radius a ≤ M*n → Size e n M →
      Size (erode e (n/m)) n M →
      (Budget ν (Recovery.Panel.mass ν a) H ε
        (rect (erode e (n/m/2)) \ rect (erode e (2*(n/m)))) (rect e)
        (neighborhood (rect (inflate e (12*n))) \ rect (inflate e (12*n)))) ∧
      Budget ν (Recovery.Panel.mass ν a) H ε
        (rect (inflate e (2*(n/m))) \ rect (inflate e (n/m/2)))
        (rect (inflate e (12*n)) \ rect e) (rect (erode e (12*n))) := by
  obtain ⟨C,hC,hI⟩ := increment_free hν M
  obtain ⟨m,hm⟩ := exists_nat_gt (C / (ε/2))
  have hp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm' : 0 < m := Nat.cast_pos.mp hp
  have hc : C / m ≤ ε/2 :=
    (div_le_iff₀ hp).mpr (((div_lt_iff₀ (half_pos hε)).mp hm).le.trans_eq (mul_comm ..))
  let L := m*200
  obtain ⟨H,hH,hs⟩ := Screen.free hν (Cover.count M L) (ε/2) (half_pos hε)
  have ht : Tendsto (fun n : ℕ => n/m/100) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by decide : 100 ≠ 0)).comp
      (Nat.tendsto_div_const_atTop hm'.ne')
  refine ⟨m,H * factor (M*L),hm',mul_pos hH (factor_pos _),?_⟩
  filter_upwards [hI,ht.eventually hs,ht.eventually_ge_atTop 1] with n hi hs' hr
  intro a e ha he he'
  have hk : 100*(n/m/100) ≤ n/m := by omega
  have hn := Nat.div_le_self n m
  have hl : n ≤ L*(n/m/100) := by
    refine (Nat.lt_mul_div_succ n hm').le.trans ?_
    unfold L
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hu : Layer.radius a ≤ M*L*(n/m/100) := by
    rw [Nat.mul_assoc]
    exact ha.trans (Nat.mul_le_mul_left M hl)
  have hi' := hi m (n/m) hm' (by omega) (Nat.mul_div_le n m)
  constructor
  · refine rescale hν (inner_budget hν he hr hk hn hl hs' ?_) hr hu
    intro B hb
    exact ((hi' _ he' B).1 hb).trans (add_le_add_right hc _)
  refine rescale hν (outer_budget hν he hr hk hn hl hs' ?_) hr hu
  exact ((hi' _ he _).2 (Subset.refl _) _ (Subset.refl _)).trans (add_le_add_right hc _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Fit
end
