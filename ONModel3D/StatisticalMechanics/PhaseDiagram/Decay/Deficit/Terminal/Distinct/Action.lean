module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Transfer

/-! The normal transfer acts on Appell readings by common translations, yielding the pointwise-in-position form of slow/translate.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset MeasureTheory Ratio.Trace.Shift
open Report Deficit.Subspace
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {β A : ℝ} {p : ℤ} {R r d b k : ℕ}

/-- The arbitrary order difference of the zero-field reading, without the reports. -/
def reading (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R b : ℕ) (x : Fin k → Site) (σ : SpinConfiguration N) : ℝ :=
  diff b (fun y => appellAt i j ν R y σ) x

theorem move_act (hs : IsReflectionPositiveState ν.toMeasure) (m : ℕ) (x : Fin k → Site) :
    act (tau normal.v^m) (appellAt i j ν R x) =
      appellAt i j ν R (fun a => slide m (x a)) := by
  rw [← tau_nsmul,normal_eq,act_tau]
  funext σ
  exact (appell_shift hs m x σ).symm

theorem read_act (hs : IsReflectionPositiveState ν.toMeasure) (b : ℕ) (x : Fin k → Site) :
    reading i j ν R b x = act ((tau normal.v^2-1)^b) (appellAt i j ν R x) := by
  induction b generalizing x with
  | zero =>
    simp only [pow_zero,map_one,one_apply_eq_self]
    funext σ
    rw [reading,diff_zero]
  | succ b ih =>
    have h₁ : act (tau normal.v^2) (appellAt i j ν R x) = appellAt i j ν R (advance 1 x) := by
      rw [move_act hs]
      unfold advance
      simp only [Nat.cast_one,mul_one,Nat.cast_ofNat]
    rw [pow_succ,act_mul,map_sub,map_one,LinearMap.sub_apply,one_apply_eq_self,h₁,
      map_sub,← ih,← ih]
    funext σ
    rw [Pi.sub_apply,reading,diff_succ]
    rfl

theorem tame_reading (hs : IsReflectionPositiveState ν.toMeasure) (b : ℕ) (x : Fin k → Site) :
    Tame (reading i j ν R b x) := by
  rw [read_act hs]
  exact tame (continuous_bound (continuous_act _ (Mirror.appell_continuous _)))

def back (m : ℕ) (x : Fin k → Site) : Fin k → Site := fun a => slide (-m) (x a)

theorem back_injective (m : ℕ) : Function.Injective (back (k := k) m) :=
  fun _ _ he => funext fun a => slide_inj _ (congrFun he a)

theorem read_back (hs : IsReflectionPositiveState ν.toMeasure) (m b : ℕ) (x : Fin k → Site) :
    reading i j ν R b x =
      act ((tau normal.v^2-1)^b * tau normal.v^m) (appellAt i j ν R (back m x)) := by
  rw [read_act hs,act_mul,move_act hs]
  simp only [back,slide_slide,neg_add_cancel,Mirror.slide_zero]

theorem back_room (hb : b ≤ r) : depth A R r / r * b ≤ depth A R r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ hb).trans (Nat.mul_div_le _ _)

/-- Equation (2) before the final square sum in position. -/
theorem drawn_read (h : Threshold.BoundaryState β ν) (hr : 1 ≤ r) (hb : b ≤ r)
    (x : Fin k → Site) (hx : ∀ a, x a ∈ outside A R r p) :
    (∫ σ, drawn ν p (reading i j ν R b x) σ ^ 2 ∂ν.toMeasure) ≤
      ((2*(r:ℝ)/depth A R r)^b * forecast i j ν R 2 p (back (depth A R r / r * b) x))^2 := by
  let m := depth A R r / r * b
  have hs := (Current.signed h).1
  have hm := transfer hs hr (depth_one A R r) b
  have hf : Above normal (2*p) (appellAt i j ν R (back m x)) := by
    refine above fun a => ?_
    have he : p + depth A R r ≤ back m x a 0 :=
      (mem_front₀.mp (back_slot (back_room hb) (hx a))).1
    omega
  rw [read_back hs m,form_drawn h (hm.above hf),← form_forecast h hf]
  exact pow_le_pow_left₀ size_nonneg (hm.bound hf) 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
