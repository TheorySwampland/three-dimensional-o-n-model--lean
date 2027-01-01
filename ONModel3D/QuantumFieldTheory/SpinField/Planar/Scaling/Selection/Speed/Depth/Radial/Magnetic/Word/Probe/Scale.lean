module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Extract

/-! The exponential scale of a diverging depth has linear logarithmic window and remains inside the original interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe

open Finset Filter Real
open scoped Topology Classical

variable {l L : Filter ℕ} {T j : ℕ → ℕ}

def scale (j : ℕ → ℕ) (s : ℕ) := exp (-(j s:ℝ))

theorem window_eq (j : ℕ → ℕ) (s : ℕ) : Meet.window (scale j) s = 1+j s := by
  rw [Meet.window,scale,log_exp,sub_neg_eq_add]

theorem positive (hj : Tendsto j L atTop) : Meet.PositiveScale L (scale j) :=
  ⟨Eventually.of_forall fun _ => exp_pos _,(tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
    (tendsto_natCast_atTop_atTop.comp hj)⟩

theorem short (hj : Tendsto j L atTop) (ht : ∀ᶠ s in L, j s ≤ T s) :
    Meet.window (scale j) =O[L] fun s => (T s:ℝ) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [hj.eventually_ge_atTop 1,ht] with s hs hu
  rw [window_eq,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),two_mul]
  exact add_le_add (by exact_mod_cast hs.trans hu) (by exact_mod_cast hu)

theorem room (hj : Tendsto j L atTop) (ht : ∀ᶠ s in L, j s ≤ T s) :
    ∀ᶠ s in L, ∀ B : ℕ, (j s:ℝ) ≤ (B+1:ℝ)*Meet.window (scale j) s ∧
      (-(j s:ℤ)).natAbs ≤ T s ∧ (-(j s:ℤ)+1).natAbs ≤ T s := by
  filter_upwards [hj.eventually_ge_atTop 1,ht] with s hs hu B
  rw [window_eq]
  exact ⟨(le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left
    (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))),by omega,by omega⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe
end
