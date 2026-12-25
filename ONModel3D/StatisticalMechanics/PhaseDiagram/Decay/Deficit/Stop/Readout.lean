module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Read
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Vector
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Single
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Halt

/-! The change of the covariances at their own readings, from the change of the frozen column up to
the common stop, non-gaussianity/positive/active.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset MeasureTheory Ladder

variable {V : Type} [Fintype V] [DecidableEq V] {K m J : ℕ} {site : Fin K → V}

/-- The table of a cell. -/
def table (a : Endpoint.Cell J K V) : Walk.Entry V := ⟨a.1,a.2.1⟩

/-- The endpoint of a cell. -/
def final (a : Endpoint.Cell J K V) : ℕ := a.2.2.val

open scoped Classical in
theorem readout {A : ℝ} {L N : ℕ} (hL : 1 ≤ L) (H : V → ℕ) {v : ℝ} (hv : 0 < v)
    (hm : ∀ x, Endpoint.count site x K ≤ m) (hm1 : 1 ≤ m) (hJ : 1 ≤ J)
    (b : ℕ → Record K → Walk.Entry V → ℝ) (act : ℕ → Record K → Prop) (ξ : Record K) :
    (∑ k : Fin K, if Schatten.live act k ξ then
      (b k ξ ⟨1,fun _ => site k⟩ - b 0 ξ ⟨1,fun _ => site k⟩) ^ 2 else 0) / m ≤
      8 * v^2 * ‖vector (final (J := J)) (Endpoint.coef site m A L N H v) table
          (Schatten.halted act b) K ξ -
        vector (final (J := J)) (Endpoint.coef site m A L N H v) table (Schatten.halted act b) 0 ξ‖ ^ 2 := by
  let φ (k : ℕ) (x : V) : ℝ := Schatten.halted act b k ξ ⟨1,fun _ => x⟩
  let Z (k : ℕ) (a : Endpoint.Cell J K V) : ℝ := Endpoint.coef site m A L N H v a *
    Schatten.halted act b (min k (final a)) ξ (table a)
  have h₁ := Endpoint.read_le (J := J) (A := A) (T := N) hL H hv hm hm1 hJ φ (Z K) (Z 0)
    (fun k => by
      have h₂ : min K (k.castSucc : Fin (K+1)).val = k := by
        rw [Fin.val_castSucc]
        exact min_eq_right k.isLt.le
      simp only [Z,final,h₂,φ,table])
    (fun k => by simp only [Z,Nat.zero_min,φ,table])
  have h₂ : ‖vector (final (J := J)) (Endpoint.coef site m A L N H v) table (Schatten.halted act b) K ξ -
      vector (final (J := J)) (Endpoint.coef site m A L N H v) table (Schatten.halted act b) 0 ξ‖ ^ 2 =
        ∑ a, (Z K a - Z 0 a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun a _ => by rw [Real.norm_eq_abs,sq_abs]; rfl
  rw [h₂]
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg m)) h₁
  split_ifs with h
  · simp only [φ,Schatten.halted,Schatten.clock_live h,Schatten.clock_zero]
    exact le_rfl
  · exact sq_nonneg _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
