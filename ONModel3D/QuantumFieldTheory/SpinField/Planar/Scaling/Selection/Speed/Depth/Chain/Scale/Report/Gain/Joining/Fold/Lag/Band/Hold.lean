module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Close the time induction within a single measured window. A large rate is allowed at the fixed initial time, while the recurrence pays a small prescribed rate thereafter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset Network Critical
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {K j k h i n : ℕ} {a δ P C : ℝ}
open TreeJet (late later_iff late_high)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {T : ℕ → ℕ}
    {Y : ℕ → X → X → Field κ} {M ε : ℝ}

def Initial (l : Filter ℕ) (T : ℕ → ℕ) (Y : ℕ → X → X → Field κ)
    (F : Flow.Frame κ) (K k : ℕ) : Prop :=
  ∃ M : ℝ, ∀ᶠ z in late l T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
    ∀ i, Live F K z.2 i → ∀ c h, h ≤ k → |Y z.1 x y z.2 i c h| ≤ exp (M*z.2)

def Holding (l : Filter ℕ) (T : ℕ → ℕ) (Y : ℕ → X → X → Field κ)
    (F : Flow.Frame κ) (K k : ℕ) (a : ℝ) : Prop :=
  ∃ C ≥ (1:ℝ), ∀ᶠ z in late l T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
    peak (Y z.1 x y) F K k a z.2 ≤ C

theorem hold (ha : 0 < a) (h : Initial l T Y F K k)
    (hs : ∀ᶠ z in late l T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → Step (Y z.1 x y) F K k a z.2) :
    Holding l T Y F K k a := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨D,hD⟩ := interval.mp (hM.and hs)
  let C := 1+exp (M*D)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Real.exp_pos _).le
  refine ⟨C,hC,interval.mpr ⟨D,?_⟩⟩
  filter_upwards [hD] with s hs j hj x hx y hy
  obtain ⟨hd,hu⟩ := mem_Icc.mp hj
  apply iterate _ ha hC _ _ hd
  · apply peak_le _ (zero_le_one.trans hC)
    intro i hi c h hh
    have he := (hs D (mem_Icc.mpr ⟨le_rfl,hd.trans hu⟩)).1 x hx y hy i hi c h hh
    exact he.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (zero_le_one.trans hC) (level_one ha.le D h)))
  intro r hr
  obtain ⟨hd',hr'⟩ := mem_Ioc.mp hr
  exact (hs r (mem_Icc.mpr ⟨hd'.le,hr'.trans hu⟩)).2 x hx y hy

theorem enlarge (h : a * ((k:ℝ)+1) < ε) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C * level a j k ≤ exp (ε*j) := by
  have ht : Tendsto (fun j : ℕ => (ε - a*((k:ℝ)+1))*(j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr h)
  filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop C] with j hj
  refine (mul_le_mul_of_nonneg_right hj (level_pos ..).le).trans_eq ?_
  rw [Function.comp_apply,level,← Real.exp_add,sub_mul,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
