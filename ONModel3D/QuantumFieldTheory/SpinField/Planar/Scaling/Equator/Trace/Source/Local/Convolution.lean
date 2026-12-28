module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Displacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Capacity

/-! Move a derivative of a translated spin observable onto the
coefficient of the lattice convolution. Enlarge the cube by one
layer at each step to retain the whole support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Construction.Displacement (step_mem negative_mem origin_mem)
open Difference (delta step)
open QFTInfra.LatticeMaximalCorrelation (shift_shift shift_sub shift_zero)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

def collect (M : ℕ) (F : Site → Observable) : Observable :=
  fun σ => ∑ y ∈ box M, move (-y) (F y) σ

def back (i : Fin 3) (F : Site → Observable) (y : Site) :=
  F (y - step i) - F (y + step i)

variable {M : ℕ} {F : Site → Observable} {u : Site}

private theorem outside (hy : u ∈ box 1) (x : Site) (hx : x ∉ box (M + 1)) :
    x + u ∉ box M := by
  intro h
  apply hx
  rw [mem_box_norm, Nat.cast_add]
  simpa only [add_sub_cancel_right] using
    (norm_sub_le (x + u) u).trans (add_le_add (mem_box_norm.mp h) (mem_box_norm.mp hy))

theorem back_support (h : ∀ x ∉ box M, F x = 0) (i : Fin 3) :
    ∀ x ∉ box (M + 1), back i F x = 0 := by
  intro x hx
  have hp : x + step i ∉ box M := outside (step_mem i) x hx
  have hm : x - step i ∉ box M := outside (negative_mem i) x hx
  rw [back, h _ hp, h _ hm, sub_zero]

theorem collect_sub (M : ℕ) (F G : Site → Observable) :
    collect M (fun y => F y - G y) = collect M F - collect M G := by
  funext σ
  simp only [collect, shift_sub, Pi.sub_apply, Finset.sum_sub_distrib]

theorem collect_translate (h : ∀ x ∉ box M, F x = 0) (hu : u ∈ box 1) :
    collect M (fun y => move u (F y)) =
      collect (M + 1) (fun y => F (y + u)) := by
  have hs : (box M).image (· - u) ⊆ box (M + 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_box_norm, Nat.cast_add]
    exact (norm_sub_le y u).trans (add_le_add (mem_box_norm.mp hy) (mem_box_norm.mp hu))
  funext σ
  rw [collect, collect]
  refine Eq.trans ?_ (Finset.sum_subset hs ?_)
  · rw [Finset.sum_image (show Function.Injective (fun y : Site => y - u) by
      exact fun y z h' => add_right_cancel (show y + -u = z + -u from h')).injOn]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sub_add_cancel, shift_shift, show -(y - u) = -y + u by abel]
  · intro x _ hx
    have he : x + u ∉ box M := fun hh =>
      hx (Finset.mem_image.mpr ⟨x + u, hh, add_sub_cancel_right _ _⟩)
    rw [h _ he]
    rfl

theorem collect_difference (h : ∀ x ∉ box M, F x = 0) (i : Fin 3) :
    collect M (fun y => difference i (F y)) = collect (M + 1) (back i F) := by
  rw [show (fun y => difference i (F y)) =
    (fun y => move (-step i) (F y) - move (step i) (F y)) from rfl,
    collect_sub, collect_translate h (show -step i ∈ box 1 from negative_mem i),
    collect_translate h (show step i ∈ box 1 from step_mem i), ← collect_sub]
  rfl

theorem collect_shift (h : ∀ x ∉ box M, F x = 0) (hu : u ∈ box 1) :
    move u (collect M F) - collect M F =
      collect (M + 1) (fun y => F (y + u) - F y) := by
  have he : move u (collect M F) = collect M (fun y => move u (F y)) := by
    funext σ
    suffices (∑ y ∈ box M, move u (move (-y) (F y)) σ) =
        ∑ y ∈ box M, move (-y) (move u (F y)) σ from this
    simp only [shift_shift, add_comm u]
  have hz := collect_translate h (origin_mem 1)
  simp only [shift_zero, add_zero] at hz
  rw [he, collect_translate h hu, collect_sub, hz]

theorem collect_twice (h : ∀ x ∉ box M, F x = 0) (i k : Fin 3) :
    collect M (fun y => difference i (difference k (F y))) =
      collect (M + 2) (back k (back i F)) := by
  have hk (x : Site) (hx : x ∉ box M) : difference k (F x) = 0 := by
    rw [h x hx, difference]
    exact sub_zero _
  have he : back i (fun y => difference k (F y)) =
      fun y => difference k (back i F y) := by
    funext y
    simp only [back, difference, shift_sub]
    abel
  rw [collect_difference (F := fun y => difference k (F y)) hk, he,
    collect_difference (back_support h i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
