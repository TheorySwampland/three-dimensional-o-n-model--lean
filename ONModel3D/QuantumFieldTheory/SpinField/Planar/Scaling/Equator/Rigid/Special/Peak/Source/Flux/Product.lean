module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cut the two distinct cubes before comparing the exterior wall.
Every term on the surface is measured at its own short wall and
at the same wall for the marked scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Entries)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw tensor)
open WallFilter (Polar Scalar Reading)
open scoped Topology

open Thermal.Exclusion.Wall.Prediction (Pin)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Displacement (origin_mem)

variable {r R : ℕ} {z : Site} {X Z : Observable} {C : ℝ}

theorem two_price (hC : 0 < C) (hc : Pin C) (hr : 1 ≤ r) (hR : 4096*r ≤ R)
    (hz : z ∈ Count.annulus r) (hX : IsBoundedObservable X) (hZ : IsBoundedObservable Z)
    (hs : DependsOn X (box r : Set Site)) (ht : DependsOn Z (box r : Set Site)) :
    prediction (shift z X * Z) R ≤ C^2 * (prediction X r * prediction Z r) := by
  let x : Fin 2 → Site := ![z, 0]
  let Y : Fin 2 → Observable := ![X, Z]
  obtain ⟨hbox, hd⟩ := Count.mem_annulus.mp hz
  have hx : Gap.Compact.ApartAt x (fun _ => r) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> linarith only [hd]
  have he (i : Fin 2) : x i ∈ box (2048*r) := by
    fin_cases i
    · exact hbox
    · exact origin_mem _
  have hb (i : Fin 2) : IsBoundedObservable (Y i) := by
    fin_cases i
    · exact hX
    · exact hZ
  have hy (i : Fin 2) : DependsOn (Y i) (box r : Set Site) := by
    fin_cases i
    · exact hs
    · exact ht
  have hp := Gap.Infinity.product_price hx (fun _ => hr) (by omega : 0 < R)
    (fun j => Shell.Arm.move_subset (he j) (by omega)) hC (fun _ => hc _ hr) hb hy
  have hw : boxWord x Y = shift z X * Z := by
    funext σ
    have h₀ : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ :=
      funext fun y => congrArg σ (zero_add y)
    simp only [boxWord, x, Y, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h₀]
    rfl
  rw [hw, Fin.prod_univ_two] at hp
  exact hp

theorem layer_price (hC : 0 < C) (hc : Pin C) (hr : 1 ≤ r) (hR : 4096*r ≤ R)
    (hX : IsBoundedObservable X) (hZ : IsBoundedObservable Z)
    (hs : DependsOn X (box r : Set Site)) (ht : DependsOn Z (box r : Set Site))
    (w : Site → ℝ) :
    prediction (Count.layer r w X * Z) R ≤ C^2 * Count.charge r w X * prediction Z r := by
  rw [Count.layer, Finset.sum_mul]
  refine (prediction_finsetSum_le R _
    (fun z => ((hX.translate z).smul (w z)).mul hZ) _).trans ?_
  rw [Count.charge, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  change prediction (w z • shift z X * Z) R ≤ _
  rw [smul_mul_assoc, prediction_smul]
  exact (mul_le_mul_of_nonneg_left (two_price hC hc hr hR hz hX hZ hs ht)
    (abs_nonneg _)).trans_eq (by ring)

theorem layer_support (hr : 1 ≤ r) (hs : DependsOn X (box r : Set Site))
    (w : Site → ℝ) :
    DependsOn (Count.layer r w X) (box (4096*r) : Set Site) := by
  intro σ τ he
  simp only [Count.layer, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun z hz =>
    congrArg (w z • ·) (Count.local_shift hr (Count.mem_annulus.mp hz).1 hs he)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux
end
