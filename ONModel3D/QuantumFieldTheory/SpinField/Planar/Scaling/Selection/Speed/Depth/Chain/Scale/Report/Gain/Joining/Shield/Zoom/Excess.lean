module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Past the first common scale, a new row of ancestors costs a
constant, independent of the number of originally marked letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Shield.Lattice (Space axis axis_dist lattice_gap packing size size_pos size_later point)
open Frontier.Letter.Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index width width_pos)

variable {m N ℓ b j q h : ℕ} {r s : ℝ} {f : ℕ → Space} {x : Space}
    {L : Experiment.Layout m} {S : Finset L.Index}

open Frontier.Letter.Initial (cap)
open Real (exp)
variable {B ρ η₀ : ℝ} {n u v a : ℕ}

theorem Cluster.extra (hh : Cluster L ℓ N S b) (hm : 0 < m) (q : ℕ) :
    (names L ℓ (b+q) S).card ≤ (names L ℓ b S).card + q * packingFee 1 := by
  have h : Follows L ℓ N b S 0 1 := by
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi⟩ := hn
      refine ⟨fun _ => point L ℓ N i,fun _ h => (Nat.not_lt_zero _ h).elim,?_⟩
      intro x hx
      exact ⟨0,le_rfl,(hh.diameter i hi x hx).trans (le_mul_of_one_le_left
        (size_pos ..).le (by norm_num))⟩
    exact ⟨fun _ => 0,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun i hi => (hn ⟨i,hi⟩).elim⟩
  simpa only [mul_zero,zero_add] using lift_count hm zero_lt_one h q

theorem pay (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hu : ρ*u ≤ 1/2) (hv : ρ*v ≤ η₀)
    (hn : n ≤ b + u*a + v*j) :
    cap B ρ n ≤ cap B ρ b * exp ((a:ℝ)/2 + η₀*j) := by
  rw [cap,cap,mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
  have h : (n:ℝ) ≤ b + (u:ℝ)*a + (v:ℝ)*j := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_left h hρ,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg j)]

theorem Cluster.payment (hh : Cluster L ℓ N S b) (hm : 0 < m)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hu : ρ * (u * packingFee 1 : ℕ) ≤ 1/2) (hv : ρ * (v * packingFee 1 : ℕ) ≤ η₀)
    (hq : q ≤ u*a + v*j) :
    cap B ρ (names L ℓ (b+q) S).card ≤
      cap B ρ (names L ℓ b S).card * exp ((a:ℝ)/2 + η₀*j) := by
  refine pay hB hρ hu hv ((hh.extra hm q).trans ?_)
  rw [Nat.add_assoc]
  refine Nat.add_le_add_left ((Nat.mul_le_mul_right _ hq).trans_eq ?_) _
  rw [Nat.add_mul,mul_right_comm u,mul_right_comm v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
