module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Panel.Definition

/-! The subdivision, height and mass cutoff are selected before
both the thermal row and the lattice rectangle. The same choices
work from either side of each boundary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit

open Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open Critical NonGaussian
open Recovery.Block (Size inflate erode)
open Recovery.Block.Fit (factor factor_pos)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {d : ℝ}

theorem choose (hu : Sheet.Screen.Uniform) (M : ℕ) (hd : 0 < d) :
    ∃ (m : ℕ) (H θ : ℝ), 1 ≤ m ∧ 0 < H ∧ 0 < θ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ β : Length.Band, (n:ℝ)*Thermal.m β ≤ θ →
      ∀ (a : Spacing) (e : Site × Site), Recovery.Layer.radius a ≤ M*n → Size e n M →
      Size (erode e (n/m)) n M →
      let ν := XY.freeState β
      (Budget ν (Recovery.Panel.mass ν a) H d
        (rect (erode e (n/m/2)) \ rect (erode e (2*(n/m)))) (rect e)
        (neighborhood (rect (inflate e (12*n))) \ rect (inflate e (12*n)))) ∧
      Budget ν (Recovery.Panel.mass ν a) H d
        (rect (inflate e (2*(n/m))) \ rect (inflate e (n/m/2)))
        (rect (inflate e (12*n)) \ rect e) (rect (erode e (12*n))) := by
  let ε := d^4/8
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,hI⟩ := increment_free M
  obtain ⟨m,hm⟩ := exists_nat_gt (C / (ε/2))
  have hp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm' : 0 < m := Nat.cast_pos.mp hp
  have hc : C / m ≤ ε/2 :=
    (div_le_iff₀ hp).mpr (((div_lt_iff₀ (half_pos hε)).mp hm).le.trans_eq (mul_comm ..))
  let L := m*200
  obtain ⟨H,θ,hH,hθ,hs⟩ := hu (Recovery.Block.Cover.count M L) (ε/2) (half_pos hε)
  have ht : Tendsto (fun n : ℕ => n/m/100) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by decide : 100 ≠ 0)).comp
      (Nat.tendsto_div_const_atTop hm'.ne')
  refine ⟨m,H * factor (M*L),min θ 1,hm',mul_pos hH (factor_pos _),lt_min hθ zero_lt_one,?_⟩
  filter_upwards [hI,ht.eventually hs,ht.eventually_ge_atTop 1] with n hi hs' hr
  intro β hmβ a e ha he he'
  have hdiv := (Nat.div_le_self (n/m) 100).trans (Nat.div_le_self n m)
  have hmβ' : ((n/m/100:ℕ):ℝ) * Thermal.m β ≤ θ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiv) (m_nonneg (Length.in_band β.property))).trans (le_min_iff.mp hmβ).1
  have hr' : Ready β M L (n/m/100) H (ε/2) := by
    intro T hT hb
    obtain ⟨Y,hy,hY⟩ := hs' β hmβ' T hT hb
    exact ⟨Y,hy,fun A B D h => (hY A B D h).1⟩
  have hν := Detect.Row.of_band β
  have hk : 100*(n/m/100) ≤ n/m := by omega
  have hn := Nat.div_le_self n m
  have hl : n ≤ L*(n/m/100) := by
    refine (Nat.lt_mul_div_succ n hm').le.trans ?_
    unfold L
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hu : Recovery.Layer.radius a ≤ M*L*(n/m/100) := by
    rw [Nat.mul_assoc]
    exact ha.trans (Nat.mul_le_mul_left M hl)
  have hi' := hi β (le_min_iff.mp hmβ).2 m (n/m) hm' (by omega) (Nat.mul_div_le n m)
  constructor
  · refine rescale hν (inner_budget hd he hr hk hn hl hr' ?_) hr hu
    intro B hb
    exact ((hi' _ he' B).1 hb).trans (add_le_add_right hc _)
  refine rescale hν (outer_budget hd he hr hk hn hl hr' ?_) hr hu
  exact ((hi' _ he _).2 (Subset.refl _) _ (Subset.refl _)).trans (add_le_add_right hc _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit
