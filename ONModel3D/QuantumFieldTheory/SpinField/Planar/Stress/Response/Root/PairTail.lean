module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Pointwise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Tail
public import Mathlib.Order.Filter.Curry

/-! A single pointwise approximation for the two probe positions
can be used along a chosen schedule or first at each fixed spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling


variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {A : ℝ} {f : ℕ → ℝ}

/-- The exponential estimate prior to averaging the magnetic probes. -/
def PairTail (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window)
    (H : Grid.Marks) (k : ℕ) (A : ℝ) (l : Filter (ℝ × ℕ)) : Prop :=
  ∀ u : Test, ∃ (R : Local.Region u) (c C q : ℝ), 0 < c ∧ 0 < C ∧
    ∀ᶠ t in l, PairBound R ν z W H k A t.1 t.2
      (C * (t.1 ^ (-q) * Real.exp (-(c * depth A t.1))))

/-- The filter corresponding to a specified lattice sequence. -/
def along (f : ℕ → ℝ) : Filter (ℝ × ℕ) := map (fun n => (f n, n)) atTop

/-- The filter corresponding to taking the lattice limit first. -/
def successive : Filter (ℝ × ℕ) := (𝓝[>] (0:ℝ)).curry atTop

theorem PairTail.tail (he : PairTail ν z W H k A (along f))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hf : Tendsto f atTop (𝓝[>] (0:ℝ)))
    (ht : Tendsto (fun n : ℕ => (n:ℝ)*f n) atTop atTop) :
    Tail ν z W H k A f := by
  intro u
  obtain ⟨R, c, C, q, hc, hC, hb⟩ := he u
  refine ⟨R, c, probePrice u C, 8 + q, hc, probePrice_pos hC u, ?_⟩
  rw [along, eventually_map] at hb
  filter_upwards [eventual_scale hA hf ht, hb] with n hn hn'
  exact hn'.estimate hn hC hν hS hk

theorem PairTail.coarse (he : PairTail ν z W H k A successive)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) : CoarseTail ν z W H k A := by
  intro u
  obtain ⟨R, c, C, q, hc, hC, hb⟩ := he u
  refine ⟨R, c, probePrice u C, 8 + q, hc, probePrice_pos hC u, ?_⟩
  rw [successive, eventually_curry_iff] at hb
  filter_upwards [coarse_scale hA, hb] with h hh hh'
  filter_upwards [hh, hh'] with n hn hn'
  exact hn'.estimate hn hC hν hS hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
