module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Prune.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Gate

/-! Delete a single vertex before estimating the response to an
aligned set. The extra term uses the ordinary unpinned dipole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired

open Filter NonGaussian.Bridge
open Thermal.Length.Weak (ghost erase erase_nonneg erase_le response_erase response_ghost)
open Thermal.Length.Source (table table_nonneg)
open Thermal.Ring.Patch (fixed tendsto_magnet)
open NonGaussian.Bridge.Chain.Signed (environment)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (o : V) (S : Finset V) {t : ℝ}

theorem Prune.magnet (ho : o ∉ S) (u : V) (hne : u ≠ o) (ht : 0 ≤ t) :
    Thermal.Ring.Patch.magnet g u S t ≤
      Thermal.Ring.Patch.magnet (environment g (Function.update (1 : V → ℝ) o 0)) u S t +
      response g 1 u o * Thermal.Ring.Patch.magnet g o S t := by
  let q := Function.update (1 : V → ℝ) o 0
  have hq (i) (hi : i ≠ o) : q i = 1 := Function.update_of_ne hi _ _
  have hz : 0 ≤ q := by
    intro i
    by_cases hi : i = o
    · subst i
      simp [q]
    rw [hq i hi]
    exact zero_le_one
  have hs (i) (hi : i ∈ S) : q i = 1 := hq i fun he => ho (he ▸ hi)
  have hQ : table q 1 ≤ 1 := by
    rintro (_|i)
    · exact le_rfl
    change q i ≤ 1
    by_cases hi : i = o
    · subst i
      simp [q]
    exact (hq i hi).le
  let G := ghost g S ht
  have he := Prune.screen G (b := none) (c := some o) (table_nonneg hz zero_le_one)
    hQ erase_nonneg erase_le rfl rfl (by
      rintro (_|i) hi hi'
      · exact (hi rfl).elim
      exact ⟨hq i (fun h => hi' (congrArg some h)),rfl⟩) (some u)
  have ha : response G (table q 1) (some u) none =
      Thermal.Ring.Patch.magnet (environment g q) u S t := by
    rw [Depletion.response_scale, Depletion.ghost_env g hs]
    simp only [table, hq u hne, Real.sqrt_one, one_mul]
    exact response_ghost _ _ ht u
  have hb := response_erase g S ht 1 u o
  rw [mul_one] at hb
  rw [ha] at he
  unfold G at he
  rw [response_ghost, response_ghost, hb] at he
  exact he

theorem prune (ho : o ∉ S) (u : V) (_hu : u ∉ S) (hne : u ≠ o) :
    fixed g u S ≤ fixed (environment g (Function.update (1 : V → ℝ) o 0)) u S +
      response g 1 u o * fixed g o S := by
  apply le_of_tendsto_of_tendsto (tendsto_magnet g u S)
    ((tendsto_magnet _ u S).add ((tendsto_magnet g o S).const_mul (response g 1 u o)))
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact Prune.magnet g o S ho u hne ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
