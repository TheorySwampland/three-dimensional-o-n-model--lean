module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Halo
import Mathlib.Tactic.NormNum

/-! A common regular parameter for every partial exterior of every drawing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set Filter Metric
open Contact (squareUnion squareUnion_open)
open Recovery.Plane.Contact (collarOuter thickening_squareUnion_closure)
open scoped Topology Classical

/-- The first entry chooses a union of outer windows or the whole plane.
The second entry lists holes to remove. -/
abbrev Mask (ι : Type*) := Option (Set ι) × Set ι

namespace Halo

variable {ι : Type*} (g : ι → Halo)

def holes (I : Set ι) (t : ℝ) : Set ℂ := ⋃ i ∈ I, (g i).hole t

def covers (K : Option (Set ι)) (t : ℝ) : Set ℂ :=
  match K with
  | none => univ
  | some J => ⋃ j ∈ J, (g j).outer t

def record (m : Mask ι) (t : ℝ) := covers g m.1 t \ holes g m.2 t

def window (m : Mask ι) (t : ℝ) := covers g m.1 t \ closure (holes g m.2 t)

theorem window_open (m : Mask ι) (t : ℝ) : IsOpen (window g m t) := by
  refine IsOpen.sdiff ?_ isClosed_closure
  cases m.1
  · exact isOpen_univ
  · exact isOpen_iUnion fun j => isOpen_iUnion fun _ => (g j).outer_open t

theorem window_le (m : Mask ι) (t : ℝ) : window g m t ⊆ record g m t :=
  sdiff_subset_sdiff (Subset.refl _) subset_closure

variable [Finite ι]

/-- The smallest margin among finitely many collars separates all
the corresponding records, even when the observed region is unbounded. -/
theorem margin {s t : ℝ} (hst : s < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : Mask ι, thickening δ (record g m s) ⊆ window g m t := by
  have hi : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ ≤ (t-s)/4*(g i).size := by
    refine eventually_all.mpr fun i => ?_
    exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds
      (mul_pos (div_pos (sub_pos.mpr hst) (by norm_num : (0:ℝ) < 4)) (g i).pos))
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hd⟩ := (hp.and hi).exists
  refine ⟨δ,hδ,?_⟩
  intro m x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  obtain ⟨hy,hn⟩ := hy
  constructor
  · cases h : m.1 with
    | none => exact mem_univ _
    | some J =>
      rw [h] at hy
      obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨i,hi,(g i).exits (hd i)
        (mem_thickening_iff.mpr ⟨y,subset_closure hi',hxy⟩)⟩
  · unfold holes
    rw [(toFinite m.2).closure_biUnion]
    intro hx'
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hx'
    apply hn
    exact mem_iUnion₂.mpr ⟨i,hi,(g i).enters (hd i)
      (mem_thickening_iff.mpr ⟨x,hi',by rwa [dist_comm]⟩)⟩

theorem window_mono (m : Mask ι) : Monotone (window g m) := by
  intro s t hst
  rcases hst.eq_or_lt with rfl|h
  · exact Subset.rfl
  obtain ⟨d,hd,he⟩ := margin g h
  exact (window_le g m s).trans ((self_subset_thickening hd _).trans (he m))

open Critical
open Recovery.Plane.Contact (exceptional exists_regular_parameter)

def Smooth (μ : FieldLaw 2) (t : ℝ) : Prop :=
  ∀ m : Mask ι, t ∉ exceptional μ (window g m)

/-- All partial exteriors and unions of collars in a countable collection
of finite drawings have a common regular parameter. -/
theorem simultaneous {K : Type*} [Countable K] {I : K → Type*} [∀ k, Finite (I k)]
    (μ : FieldLaw 2) (f : ∀ k, I k → Halo) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ k, Smooth (f k) μ t := by
  obtain ⟨t,ht,he⟩ := exists_regular_parameter μ
    (fun v : Σ k, Mask (I k) => window (f v.1) v.2) (fun _ => window_mono _ _) zero_lt_one
  exact ⟨t,ht,fun k m => he ⟨k,m⟩⟩

end Halo

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
