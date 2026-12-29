module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Metric

/-! A single family of moving observations covers the cube wall away from all
the chart seams. Its enlarged collars stay outside the inner cube. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open scoped Topology
open Recovery.Block
open Recovery.Cell
open Recovery.Block.Unit (Moving)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {q L : ℕ}

theorem scale_event (hu : StrictMono u) (hq : 0 < q) (hL : 32 ≤ L) :
    ∀ᶠ m in atTop, 1 ≤ u m/q/L ∧ 32*(u m/q/L) ≤ u m/q := by
  have hh := (Nat.tendsto_div_const_atTop (by omega : L ≠ 0)).comp
    ((Nat.tendsto_div_const_atTop hq.ne').comp hu.tendsto_atTop)
  filter_upwards [hh.eventually (eventually_ge_atTop 1)] with m hm
  exact ⟨hm,(Nat.mul_le_mul_right _ hL).trans (Nat.mul_div_le ..)⟩

theorem metric_family (h : Realizes ν S p u Q) (hq : 0 < q) (hL : 32 ≤ L) :
    Rectangles h (domain q L) (fun i m => patch ((u m/q:ℕ):ℤ) ((u m/q/L:ℕ):ℤ) i)
      (fun i m => surround ((u m/q:ℕ):ℤ) ((u m/q/L:ℕ):ℤ) i) where
  moving := moving h hq hL
  apart := (scale_event h.strict hq hL).mono fun _ hm =>
    separated (by exact_mod_cast hm.1)
  gap := by
    intro i
    have hd := half_pos (metric hq hL).1
    refine ⟨_,hd,?_⟩
    filter_upwards [(widths (L := L) h hq (by omega)).eventually
      (lt_mem_nhds (half_lt_self (metric hq hL).1))] with m hm x hx y hy
    have hs : ((u m/q/L:ℕ):ℝ) ≤ ‖x-y‖ := by
      exact_mod_cast gap i hx hy
    exact hm.le.trans (mul_le_mul_of_nonneg_left hs (Window.mesh h m).property.le)

theorem cover (h : Realizes ν S p u Q) (hq : 0 < q) (hL : 32 ≤ L) :
    ∃ α : Type, Finite α ∧ ∃ (V : α → Set (Point 2)) (A : α → ℕ → Set Site)
      (I : α → ℕ → Finset Site), (∀ i, V i ⊆ exterior q) ∧ Rectangles h V A I ∧
      ∀ᶠ m in atTop, let n := u m / q; let w := n / L;
        (∀ x : Site, x ∈ box (4*n) → (∃ k : Fin 3, |x k| = 4*(n:ℤ)) →
          (∀ k, 4*(w:ℤ) < |(|x k| - 3*(n:ℤ))|) → x ∈ ⋃ i, A i m) ∧
        (∀ i, ∃ k : Fin 3, (∀ x ∈ collar (I i m), 2*(n:ℤ) ≤ x k) ∨
          (∀ x ∈ collar (I i m), x k ≤ -(2*(n:ℤ)))) := by
  refine ⟨Tile,inferInstance,domain q L,
    fun i m => patch ((u m/q:ℕ):ℤ) ((u m/q/L:ℕ):ℤ) i,
    fun i m => surround ((u m/q:ℕ):ℤ) ((u m/q/L:ℕ):ℤ) i,
    physical hq hL,metric_family h hq hL,?_⟩
  filter_upwards [scale_event h.strict hq hL] with m hm
  refine ⟨shell hm.1 hm.2,?_⟩
  intro i
  exact outside_axis (by exact_mod_cast hm.1) (by exact_mod_cast hm.2) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Chart
end
