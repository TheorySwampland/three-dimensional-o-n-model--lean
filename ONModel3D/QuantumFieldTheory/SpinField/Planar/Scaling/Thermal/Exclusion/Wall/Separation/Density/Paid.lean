module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Tip

/-! One common position bound on the centers pays for every small
auxiliary rim and for every separated rectangular observation on
the intermediate shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable {D S J I : Finset Site} {E : Set Site} {Z : Reading}
    {n m v w : ℕ} {C ε : ℝ}

open PhaseDiagram.Pressure (box_mem_iff)

variable {x y : Site} {i k : Fin 3} {r b s t : ℕ} {a e : ℤ} {p : Pair} {B : ℝ}

def Fits (n r b : ℕ) (x y : Site) : Prop :=
  ∀ j, |x j| + b + 32*r ≤ 2*(n:ℤ) ∧ |y j| + 32*r ≤ 2*(n:ℤ)

private theorem fits_shift (hf : Fits n r b x y) (hs : |(s:ℤ)-t| ≤ b)
    (k j : Fin 3) :
    |((Pi.single k ((s:ℤ)-t) : Site) + x) j| + 32*r ≤ 2*(n:ℤ) := by
  rw [Pi.add_apply]
  have h₁ : |(Pi.single k ((s:ℤ)-t) : Site) j| ≤ (b:ℤ) := by
    by_cases h : j = k
    · rwa [h,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne h,abs_zero]
    exact Int.natCast_nonneg _
  have := abs_add_le ((Pi.single k ((s:ℤ)-t) : Site) j) (x j)
  have := (hf j).1
  omega

private theorem contained (h : ∀ j, |x j| + 32*r ≤ 2*(n:ℤ)) (hr : 0 < r)
    (z : Site) (hz : z ∈ (box r : Set Site)) : x + z ∈ box (2*n-1) := by
  apply (box_mem_iff _ _).mpr
  intro j
  rw [Pi.add_apply]
  have := (box_mem_iff _ _).mp hz j
  have hh := h j
  have := le_abs_self (x j)
  have := neg_le_abs (x j)
  omega

theorem inside (hl : Loaded i a e x y r B p) (hr : 0 < r)
    (hf : Fits n r b x y) (hs : |(s:ℤ)-t| ≤ b) (k : Fin 3) :
    DependsOn (cluster k p s t) (box (2*n-1) : Set Site) := by
  refine cluster_on hl.low hl.high ?_ (contained (fun j => (hf j).2) hr)
  rw [← Pi.single_sub]
  exact contained (fits_shift hf hs k) hr

theorem paid (hl : Loaded i a e x y r B p)
    (hik : i ≠ k) (ha : a ≤ e) (hr : 0 < r) (hp : Price 2 r B C) (hc : 0 ≤ C)
    (hf : Fits n r b x y) (hs : |(s:ℤ)-t| ≤ b) :
    Paid n (cluster k p s t) C := by
  rintro I ⟨j,hj⟩
  have h₁ := fits_shift hf hs k j
  have h₂ := (hf j).2
  have hn : 0 < n := by have := abs_nonneg (y j); omega
  constructor
  · refine (inside hl hr hf hs k).mono ?_
    intro z hz hi
    have := (box_mem_iff _ _).mp hz j
    rcases hj with hj|hj <;> have := hj z (.inl hi) <;> omega
  apply hl.cap hik ha hr hp hc
  have hx := le_abs_self (((Pi.single k ((s:ℤ)-t) : Site) + x) j)
  have hy := le_abs_self (y j)
  have hx' := neg_le_abs (((Pi.single k ((s:ℤ)-t) : Site) + x) j)
  have hy' := neg_le_abs (y j)
  rcases hj with hj|hj
  · exact ⟨j,2*(n:ℤ),.inl ⟨by omega,by omega,fun z hz => hj z (.inr hz)⟩⟩
  exact ⟨j,-(2*(n:ℤ)),.inr ⟨by omega,by omega,fun z hz => hj z (.inr hz)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end
