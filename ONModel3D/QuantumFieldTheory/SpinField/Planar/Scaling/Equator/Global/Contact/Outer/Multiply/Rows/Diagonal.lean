module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Digit.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Norm
import Mathlib.Tactic.Positivity

/-! Choose the precision on each physical row so that all the finite
label indicators retain their magnetic limits under further refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter Matrix UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator Topology

open MeasureTheory Recovery.Separation.Transfer
open Recovery.Plane.Transport (embedded)
open Equator.Plane.Bridge (Config)
open Entry (head Head)
open Redraw (flag)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}

theorem diagonal_square {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {π : ℕ → Ξ → Ω}
    {I : Type*} [Fintype I] {b : I → ℕ → ℕ → Ω → ℝ} {a : I → ℕ → Ω → ℝ} {f : I → Ξ → ℝ}
    (hπ : ∀ n, MeasurePreserving (π n) ρ ν)
    (hb : ∀ j i, Square ν (b j i) (a j i)) (ha : ∀ j, Square ρ (fun i => a j i ∘ π i) (f j)) :
    ∃ d : ℕ → ℕ, ∀ k : ℕ → ℕ, d ≤ k → ∀ j,
      Square ρ (fun i => b j i (k i) ∘ π i) (f j) := by
  let u (j : I) (i l : ℕ) := ((hb j i).varying l).toLp (b j i l)
  let x (j : I) (i : ℕ) := (hb j i).fixed.toLp (a j i)
  let y (j : I) := (ha j).fixed.toLp (f j)
  let R (i : ℕ) := Lp.compMeasurePreservingₗᵢ ℝ (π i) (hπ i) (p := 2) (E := ℝ)
  have h (i : ℕ) : ∀ᶠ l in atTop, ∀ j, dist (u j i l) (x j i) < 1 / ((i:ℝ)+1) := by
    refine eventually_all.mpr fun j => ?_
    have hu : Tendsto (u j i) atTop (𝓝 (x j i)) :=
      (Recovery.Plane.Transport.tendsto_iff (fun l => ((hb j i).varying l).coeFn_toLp) (hb j i).fixed.coeFn_toLp).mpr
        (hb j i)
    exact (tendsto_iff_dist_tendsto_zero.mp hu).eventually_lt_const (by positivity)
  choose d hd using fun i => eventually_atTop.1 (h i)
  refine ⟨d,fun k hk j => ?_⟩
  have hy : Tendsto (fun i => R i (x j i)) atTop (𝓝 (y j)) :=
    (Recovery.Plane.Transport.tendsto_iff (fun i => embedded (hπ i) (hb j i).fixed.coeFn_toLp)
      (ha j).fixed.coeFn_toLp).mpr (ha j)
  apply (Recovery.Plane.Transport.tendsto_iff (fun i => embedded (hπ i) ((hb j i).varying (k i)).coeFn_toLp)
    (ha j).fixed.coeFn_toLp).mp
  apply tendsto_of_tendsto_of_dist hy
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  change dist (R i (x j i)) (R i (u j i (k i))) ≤ _
  rw [(R i).dist_map,dist_comm]
  exact (hd i (k i) (hk i) j).le

variable {E : Type*} {ν : ProbabilityMeasure Config} {π : ℕ → Ξ → Config} {g : Ξ → E}
    {A P : Sites} {I : Type} [Fintype I] [DecidableEq I]

def Strong (ρ : Measure Ξ) (π : ℕ → Ξ → Config) (g : Ξ → E)
    {k : ℕ → ℕ} (L : E → I) (a : ∀ i, Head (A i) (P i) (k i) → I) : Prop :=
  ∀ j, Square ρ (fun i x => flag j (a i (head (A i) (P i) (k i) (π i x))))
    (fun x => flag j (L (g x)))

theorem strong_select (hπ : ∀ n, MeasurePreserving (π n) ρ ν.toMeasure)
    {L : E → I} {F : ℕ → Config → I} {a : ∀ i k, Head (A i) (P i) k → I}
    (hF : ∀ j, Square ρ (fun i x => flag j (F i (π i x))) (fun x => flag j (L (g x))))
    (ha : ∀ i, Entry.Face ν.toMeasure (A i) (P i) (F i) (a i)) :
    ∃ d : ℕ → ℕ, ∀ k : ℕ → ℕ, d ≤ k → Strong (A := A) (P := P) (k := k) ρ π g L
      (fun i => a i (k i)) := by
  exact diagonal_square (b := fun j i k σ => flag j (a i k (head (A i) (P i) k σ)))
    (a := fun j i σ => flag j (F i σ)) (f := fun j x => flag j (L (g x)))
    hπ (fun j i => ha i j) hF

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
