module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed separation gives a uniform price for the product of a small
stress table and any finite word. The outer radius may depend on the points. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical NonGaussian MeasureTheory Metric QFTInfra.Foundation
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark seed seed_price clean_prod place_leg place_ball)
open Selection.Network.Mobius.Table (value monic Clean Priced)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} (X : Column g)
    {n : ℕ} {r : ℝ}

private theorem mark_bound (n : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, 0 < e → 2*e < r → ∀ (μ : Fin n → Mark) (x : Config 2 n),
      (∀ i j, i ≠ j → 10*(r+r) < dist (x i) (x j)) →
      |value (normalizedKernel g.Q) (∏ i, Table.place (x i) (seed X.Δ X.table e (μ i)))| ≤ C := by
  obtain ⟨A,hA,hp⟩ := seed_price g.raw g.probe g.cluster X.templates hr
  obtain ⟨B,hB,hprod⟩ := Table.product hν
  obtain ⟨D,hD,hbound⟩ := Table.controlled hν
  refine ⟨D * (B^n * ∏ _ : Fin n, A), by positivity, fun e he he' μ x hsep => ?_⟩
  let R := ‖x‖ + 4*r + 1
  have hR : 0 < R := by unfold R; positivity
  have hm (i) : ‖x i‖ + 4*r < R := by
    unfold R
    linarith only [norm_le_pi_norm x i]
  let Z (i) := seed X.Δ X.table e (μ i)
  have hc (i) : Z i ∈ Clean (ball 0 r) := (hp e he he' _).1
  have hu (i) : Priced hν g.F g.p g.Q (Z i) r A := (hp e he he' _).2
  have hw := hprod g.cluster x (fun _ => r) (fun _ => A) Z hR (fun _ => hr) hc hsep hm hu
  have hz : ∏ i, Table.place (x i) (Z i) ∈ Clean (ball 0 R) := by
    have hball (i) : Table.place (x i) (Z i) ∈ Clean (ball (x i) r) := place_ball (hc i)
    refine Table.clean_mono (Set.iUnion_subset fun i w h => ?_)
      (clean_prod hball fun i j hij => ball_disjoint_ball (by linarith only [hsep i j hij,hr]))
    rw [mem_ball_zero_iff]
    have ht := dist_triangle w (x i) 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith only [ht, hm i, mem_ball.mp h,hr]
  exact (hbound g.raw g.probe g.cluster hR hz hw).1

theorem insertion_bound (k : Fin 3) (l : Fin n → Fin 2) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, 0 < e → 2*e < r → ∀ (z : Point 2) (x : Config 2 n),
      (∀ i j, i ≠ j → 10*(r+r) < dist ((Fin.cons z x : Config 2 (n+1)) i) ((Fin.cons z x : Config 2 (n+1)) j)) →
      |value (normalizedKernel g.Q) (Table.place z (X.entry k e) * monic l x)| ≤ C := by
  obtain ⟨C, hC, hc⟩ := mark_bound X (n+1) hr
  refine ⟨C, hC, fun e he he' z x hsep => ?_⟩
  let μ : Fin (n+1) → Mark := Fin.cons (.inr (k,0)) (fun i => .inl (l i))
  have h := hc e he he' μ (Fin.cons z x) hsep
  rw [Fin.prod_univ_succ] at h
  simpa only [μ, Fin.cons_zero, Fin.cons_succ, seed, place_leg, zero_add, monic, Column.entry] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
