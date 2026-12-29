module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Placement

/-! It suffices to supply one common prediction radius for the two
sources. The two radii of the outer horizontal motion are encoded by
a width and a fixed integer multiple of that width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (reflected free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell.Slide

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {P : ι → Pair} {D : ι → Set Site}
    {B C : ℝ} {i k : Fin 3} {a b d e : ι → ℤ} {q : ℕ}

variable {x y : ι → Site} {r : ι → ℕ} {c : ι → ℤ}

/-- The two centers are at opposite ends of an unused band.
Each centered reading is paid for on its own box. -/
structure Loaded (i : Fin 3) (a e : ℤ) (x y : Site) (r : ℕ) (B : ℝ) (p : Pair) : Prop where
  low : AtSite r B x p.Y
  high : AtSite r B y p.X
  below : x i + 32*r ≤ a
  above : e + 32*r ≤ y i

def Clearance (a b d e : ℤ) (n : ℕ) : Prop :=
  a + (ratioCost * (2*n) : ℕ) ≤ b ∧ b ≤ d ∧ d + (ratioCost * (2*n) : ℕ) ≤ e

theorem Loaded.space {a b d e : ℤ} {n r : ℕ} {p : Pair} {x y : Site}
    (h : Loaded i a e x y r B p) (hs : Clearance a b d e n) (hp : Price 1 r B C) :
    Space i a b d e n C p := by
  obtain ⟨hl,hm,hr⟩ := hs
  obtain ⟨hx,hy,hx',hy'⟩ := h
  exact ⟨hl,hr,hm,hx.low (by omega),hy.high (by omega),p.far_nonneg,p.near_nonneg,
    hx.pay hp (.inl hx'),hx.pay hp (.inl (by omega)),
    hy.pay hp (.inr (by omega)),hy.pay hp (.inr hy')⟩

theorem loaded_space (ht : Current.BoundedTwist) (hb : 0 < B) (hr : Tendsto r l atTop)
    (h : ∀ᶠ j in l, Loaded i (a j) (e j) (x j) (y j) (r j) B (P j))
    (hs : ∀ᶠ j in l, Clearance (a j) (b j) (d j) (e j) (n j)) :
    ∃ C > (0:ℝ), ∀ᶠ j in l, Space i (a j) (b j) (d j) (e j) (n j) C (P j) := by
  obtain ⟨C,hC,hp⟩ := price ht 1 hb
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hs,hr.eventually hp] with j hj hs' hp'
  exact hj.space hs' hp'

/-- A finite slab can be tested by any bounded angle reading. -/
theorem compact_slab (ht : Current.BoundedTwist) (hik : i ≠ k) (hb : 0 < B)
    (hr : Tendsto r l atTop) (hn : Tendsto n l atTop)
    (h : ∀ᶠ j in l, Loaded i (a j) (e j) (x j) (y j) (r j) B (P j))
    (hs : ∀ᶠ j in l, Clearance (a j) (b j) (d j) (e j) (n j))
    (hd : ∀ᶠ j in l, (D j).Finite ∧ D j ⊆ upper i (b j) ∩ lower i (d j))
    (hf : ∀ᶠ j in l, D j ⊆ lower k (c j) ∧
      c j + 32*r j ≤ (q*n j:ℕ) + x j k ∧ c j + 32*r j ≤ (q*n j:ℕ) + y j k) :
    Dominates l D (fun _ => vacuum) (fun j => (fieldMeasure (P j)).toMeasure) := by
  obtain ⟨C,hC,hg⟩ := loaded_space ht hb hr h hs
  obtain ⟨M,_,hm⟩ := price ht 2 hb
  refine dominates (q := q) (B := M) hik hn hC hg hd ?_
  filter_upwards [hr.eventually hm,h,hf,hs,hr.eventually (eventually_gt_atTop 0)]
    with j hp hj hf' hs' hr'
  refine distant hik hj.low hj.high hp ?_ hf'.2.1 hf'.2.2 hf'.1
  obtain ⟨hl,hmid,hu⟩ := hs'
  have := hj.below
  have := hj.above
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
