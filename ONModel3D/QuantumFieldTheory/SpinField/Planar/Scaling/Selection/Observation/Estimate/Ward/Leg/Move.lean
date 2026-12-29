module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Path

/-! # Motion of separated magnetic moments and their centered differences -/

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

open Construction.Displacement (step_mem negative_mem)

variable {C : ℝ}

open Discrete.Cover.Increment (path grid_distance grid_distance_root)

variable {r M : ℕ} {v : Fin m → Site}

theorem Prices.single_move (hν : IsFreeBoundaryState betaChi ν)
    (hp : Prices ν L B) (hA : 0 < A) (hc : ProductControl ν A)
    (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    (hy : ∀ i, 24*(L:ℝ) ≤ ‖y-x i‖)
    (hX : IsBoundedObservable X) (hs : DependsOn X (box L : Set Site))
    (hr : r ≤ L) (hv : ∀ i, v i ∈ box r) (l : Fin m → Fin 2) :
    |moment ν l (x+v) X y - moment ν l x X y| ≤
      m*3*(r:ℝ)*(A * prediction X L * (A * (B * magnet ν L))^m / L) := by
  have hl : 0 < L := by have := hp.large; omega
  have hB := hp.positive
  have hu := magnet_pos hν hl
  have hw := prediction_nonneg X L
  refine path (fun z => moment ν l z X y) x v r (by positivity) hv ?_
  intro w hw i j
  rw [le_div_iff₀' (Nat.cast_pos.mpr hl)]
  exact hp.root hA hc (grid_distance_root hr hx hy hw hp.large) hX hs l i j

theorem Prices.increment_move (hν : IsFreeBoundaryState betaChi ν)
    (hp : Prices ν L B) (hA : 0 < A) (hc : ProductControl ν A)
    (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    (hr : r+1 ≤ L) (hv : ∀ i, v i ∈ box r) (l : Fin m → Fin 2) (i : Fin m) (j : Fin 3)
    (b : Fin m → Site) (hb : ∀ a, b a ∈ box 1) :
    |increment ν l i j (x+v+b) - increment ν l i j (x+b)| ≤
      m*3*(r:ℝ)*((A * (B * magnet ν L))^m / (L:ℝ)^2) := by
  have hl : 0 < L := by omega
  have hB := hp.positive
  have hu := magnet_pos hν hl
  rw [add_right_comm x v b]
  refine path (increment ν l i j) (x+b) v r (by positivity) hv ?_
  intro w hw a k
  rw [le_div_iff₀' (sq_pos_of_pos (Nat.cast_pos.mpr hl)),add_assoc x b w]
  have hw' (t) : (b+w) t ∈ box (r+1) := by
    rw [Pi.add_apply,add_comm (b t) (w t)]
    exact Construction.Displacement.add_mem (hw t) (hb t)
  exact hp.increment_le hA hc (grid_distance hr hx hw' hp.large) l i a j k

theorem negative (i : Fin m) (j : Fin 3) :
    Estimate.step i j (-1) = -Estimate.step i j 1 := by
  funext a k
  by_cases ha : a = i
  · subst a
    by_cases hk : k = j <;> simp [Estimate.step,hk]
  simp [Estimate.step,ha]

theorem jump_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : Fin m → Fin 2)
    (x : Fin m → Site) (i : Fin m) (j : Fin 3) :
    Ward.jump ν l x i j = increment ν l i j x +
      increment ν l i j (x + -Estimate.step i j 1) := by
  rw [Ward.jump,negative,increment,increment,
    show x + -Estimate.step i j 1 + Estimate.step i j 1 = x by abel]
  ring

theorem Prices.jump_move (hν : IsFreeBoundaryState betaChi ν)
    (hp : Prices ν L B) (hA : 0 < A) (hc : ProductControl ν A)
    (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    (hr : r+1 ≤ L) (hv : ∀ i, v i ∈ box r) (l : Fin m → Fin 2) (i : Fin m) (j : Fin 3) :
    |Ward.jump ν l (x+v) i j - Ward.jump ν l x i j| ≤
      2 * (m*3*(r:ℝ)*((A * (B * magnet ν L))^m / (L:ℝ)^2)) := by
  have hg := hp.increment_move hν hA hc hx hr hv l i j
  have hz := hg 0 (fun _ => Construction.Displacement.origin_mem _)
  simp only [add_zero] at hz
  rw [jump_eq,jump_eq,add_sub_add_comm,two_mul]
  refine (abs_add_le _ _).trans (add_le_add hz (hg _ ?_))
  intro a
  by_cases ha : a = i
  · subst a
    rw [Pi.neg_apply,Estimate.step,Pi.single_eq_same]
    exact negative_mem j
  rw [Pi.neg_apply,Estimate.step,Pi.single_eq_of_ne ha,neg_zero]
  exact Construction.Displacement.origin_mem _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Leg
end
