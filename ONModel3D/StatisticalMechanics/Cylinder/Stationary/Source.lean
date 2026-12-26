module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel
import Mathlib.Tactic

/-! Real shifts of the vertical bond coordinates, with the vacuum factors absorbed into the one-layer weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N L : ℕ+} {β : ℝ}

abbrev Source (N L : ℕ+) := Square L × Fin N → ℝ

def price (u : Source N L) := (∑ q, u q ^ 2) / 2

def reading (u : Source N L) (s : Layer N L) :=
  ∑ q, u q * (s q.1).val q.2

def shifted (u : Source N L) (q : Square L × Fin N) : C(Layer N L, ℝ) :=
  ⟨fun s => (s q.1).val q.2 + u q, by fun_prop⟩

theorem continuous_reading (u : Source N L) : Continuous (reading u) := by
  unfold reading
  fun_prop

def side (β : ℝ) (u : Source N L) : C(Layer N L, ℝ) :=
  ⟨fun s => Real.exp (β * (horizontal s / 2 - reading u s - price u)) / wave N L β s,
    (continuous_const.mul (((Vacuum.continuous_horizontal.div_const _).sub
      (continuous_reading u)).sub continuous_const)).rexp.div₀ (wave N L β).continuous
        (fun s => (wave_pos β s).ne')⟩

theorem price_zero (N L : ℕ+) : price (0 : Source N L) = 0 := by simp [price]

theorem reading_zero (s : Layer N L) : reading 0 s = 0 := by simp [reading]

theorem P_one (β : ℝ) (s t : Layer N L) :
    P N L β 1 s t * (Vacuum.lead N L β * wave N L β s * wave N L β t) =
      kernel β s t := by
  have h := P_eq β 1 s t
  rw [pow_one] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
