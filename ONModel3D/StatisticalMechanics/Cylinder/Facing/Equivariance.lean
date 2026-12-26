module

public import ONModel3D.StatisticalMechanics.Cylinder.Facing.Average

/-! The stationary transition density is invariant under common rotations and translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Facing

open MeasureTheory Direction
open Cylinder.Frame
open Vacuum (turn orthogonal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+} {β : ℝ} {m : ℕ}

open FixedCenter Stationary

theorem power_fixed (β : ℝ) (u : Layer N L ≃ₜ Layer N L)
    (hu : MeasurePreserving u (Vacuum.law N L) (Vacuum.law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) (m : ℕ) (s t : Layer N L) :
    Spectral.power N L β m (u s, u t) = Spectral.power N L β m (s,t) := by
  have hK (x y : Layer N L) : Vacuum.K N L β (u x,u y) = Vacuum.K N L β (x,y) :=
    congrArg Complex.ofReal (hk x y)
  unfold Spectral.power
  generalize m - 1 = n
  induction n generalizing s t with
  | zero => exact hK s t
  | succ n ih =>
    rw [Large.Cylinder.power_succ, Large.Cylinder.comp_apply, Large.Cylinder.comp_apply,
      ← hu.integral_comp u.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact congrArg₂ (· * ·) (hK s x) (ih x t)

theorem P_fixed (β : ℝ) (u : Layer N L ≃ₜ Layer N L)
    (hu : MeasurePreserving u (Vacuum.law N L) (Vacuum.law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) (m : ℕ) (s t : Layer N L) :
    P N L β m (u s) (u t) = P N L β m s t := by
  rw [P, P, power_fixed β u hu hk, wave_fixed β u hu hk, wave_fixed β u hu hk]

theorem P_turn (β : ℝ) (m : ℕ) (g : GroupO N) (s t : Layer N L) :
    P N L β m (turn L g s) (turn L g t) = P N L β m s t :=
  P_fixed β _ (Vacuum.turn_preserving L g) (Vacuum.kernel_turn β g) m s t

theorem P_translate (β : ℝ) (m : ℕ) (y : Square L) (s t : Layer N L) :
    P N L β m (Copy.translate N y s) (Copy.translate N y t) = P N L β m s t :=
  P_fixed β _ (Copy.translate_preserving N y) (Copy.kernel_translate β y) m s t

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Facing
end
