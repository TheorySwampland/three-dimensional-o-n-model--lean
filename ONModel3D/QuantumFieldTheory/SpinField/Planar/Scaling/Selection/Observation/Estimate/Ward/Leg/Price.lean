module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # A uniform magnetic prediction bound through order two -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Construction.Transfer (productWord group group_bounded)
open Construction.Displacement renaming step → axisStep
open Discrete (moment)
open Discrete.Common (spin spin_local)
open QFTInfra.LatticeMaximalCorrelation (shift incr)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveConfig
open Gap.Compact (ApartAt ProductControl)
open Thermal.Dose.Transport (magnet magnet_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {m L : ℕ}
    {X : Observable} {Y : Fin m → Observable} {l : Fin m → Fin 2}
    {x : Fin m → Site} {y : Site} {A B : ℝ}

open Thermal.Exclusion.Wall.Response.Vector (spin_prediction_upper)

structure Prices (ν : ProbabilityMeasure (SpinConfiguration 2)) (L : ℕ) (B : ℝ) : Prop where
  large : 2 ≤ L
  positive : 0 < B
  value : ∀ d, prediction (spin d) L ≤ B * magnet ν L
  first : ∀ d j, (L:ℝ) * prediction (incr (axisStep j) (spin d)) L ≤ B * magnet ν L
  second : ∀ d j k, (L:ℝ)^2 * prediction
    (incr (axisStep j) (incr (axisStep k) (spin d))) L ≤ B * magnet ν L

theorem prices (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℕ in atTop, Prices ν L B := by
  have hd := Shell.detects hν Current.bounded_twist
  obtain ⟨C,hC,hc⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  obtain ⟨B₀,h₀,hb₀⟩ := spin_prediction_upper hν hC hc
  obtain ⟨B₁,h₁,hb₁⟩ := Discrete.Cover.Increment.first hν hd
  obtain ⟨B₂,h₂,hb₂⟩ := Discrete.Cover.Increment.second hν hd
  refine ⟨B₀+B₁+B₂,by positivity,?_⟩
  filter_upwards [hb₁,hb₂,eventually_ge_atTop 2] with L h g hL
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu := (magnet_pos hν (show 0 < L by omega)).le
  refine ⟨hL,by positivity,fun d => (hb₀ L (by omega) d).trans
    (mul_le_mul_of_nonneg_right (by linarith) hu),?_,?_⟩
  · intro d j
    rw [mul_comm]
    exact ((le_div_iff₀ hl).mp (h d j)).trans (mul_le_mul_of_nonneg_right (by linarith) hu)
  intro d j k
  rw [mul_comm]
  exact ((le_div_iff₀ (sq_pos_of_pos hl)).mp (g d j k)).trans
    (mul_le_mul_of_nonneg_right (by linarith) hu)

def scale (L : ℕ) (i a : Fin m) : ℝ := if a = i then L else 1

theorem scale_nonneg (L : ℕ) (i a : Fin m) : 0 ≤ scale L i a := by
  unfold scale
  split <;> positivity

theorem scale_prod (L : ℕ) (i : Fin m) : ∏ a, scale L i a = L := by
  simp [scale]

theorem scale_self (L : ℕ) (i : Fin m) : scale L i i = L := by simp [scale]

theorem scale_ne {i a : Fin m} (h : a ≠ i) (L : ℕ) : scale L i a = 1 :=
  ite_eq_right h

theorem Prices.change (h : Prices ν L B) (l : Fin m → Fin 2)
    (i : Fin m) (j : Fin 3) (a : Fin m) :
    scale L i a * prediction (advance (spins l) i j a) L ≤ B * magnet ν L := by
  by_cases ha : a = i
  · subst a
    rw [scale_self,advance,Function.update_self]
    exact h.first (l i) j
  rw [scale_ne ha,one_mul,advance,Function.update_of_ne ha]
  exact h.value (l a)

theorem Prices.twice (h : Prices ν L B) (l : Fin m → Fin 2)
    (i b : Fin m) (j k : Fin 3) (a : Fin m) :
    scale L b a * scale L i a *
      prediction (advance (advance (spins l) i j) b k a) L ≤ B * magnet ν L := by
  by_cases ha : a = b
  · subst a
    rw [scale_self,advance,Function.update_self]
    by_cases hb : b = i
    · subst b
      rw [scale_self,← sq,advance,Function.update_self]
      exact h.second (l i) k j
    rw [scale_ne hb,mul_one,advance,Function.update_of_ne hb]
    exact h.first (l b) k
  rw [scale_ne ha,one_mul,advance,Function.update_of_ne ha]
  exact h.change l i j a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg
end
