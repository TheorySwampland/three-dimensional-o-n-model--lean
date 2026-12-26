module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection.Trace

/-! Combining the orthonormal systems of disjoint complete cells into the
coordinates used in screening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection

open Finset

variable {o x : Site} {d k : ℕ} {b : ℝ} {S : Finset Site}

/-- The kernel is chosen before specifying the finite union of cells. -/
def entry (o : Site) (d k : ℕ) (x y : Site) : ℝ := kernel k (cell o d x) x y

theorem low (o : Site) (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : cost k ≤ b) :
    Low o d k b (entry o d k) where
  side := hd
  support x y h := by_contra fun hy => h (kernel_zero k x hy)
  bound x y := (kernel_bound o hk hd x y).trans (div_le_div_of_nonneg_right hb (by positivity))
  symmetric x y := by
    unfold entry
    by_cases hy : y ∈ cell o d x
    · rw [cell_eq_of_mem hy]
      exact kernel_symm _ _ _ _
    · rw [kernel_zero k x hy, kernel_zero k y (fun hx => hy (mem_cell_symm hx))]
  square x y := by
    unfold entry
    refine Eq.trans (sum_congr rfl fun z hz => ?_) (kernel_square k (cell o d x) x y)
    rw [cell_eq_of_mem hz]
  keep x _ he := kernel_keep (mem_cell_self o hd x) he

/-- Use each cell once, even when many points give the same cell. -/
abbrev Tile (o : Site) (d : ℕ) (S : Finset Site) := ↥(S.image (cell o d))

abbrev Direction (o : Site) (d k : ℕ) (S : Finset Site) :=
  Σ C : Tile o d S, Index k C.val

def vector (a : Direction o d k S) : Site → ℝ := coord k a.1.val a.2

theorem tile_at (C : Tile o d S) (hx : x ∈ C.val) : cell o d x = C.val := by
  obtain ⟨z,_,hz⟩ := mem_image.mp C.property
  rw [← hz] at hx ⊢
  exact cell_eq_of_mem hx

theorem vector_support (a : Direction o d k S) :
    ∃ x ∈ S, ∀ y, vector a y ≠ 0 → y ∈ cell o d x := by
  obtain ⟨x,hx,he⟩ := mem_image.mp a.1.property
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [he]
  exact by_contra fun h => hy (coord_zero h a.2)

theorem vector_kernel (k : ℕ) (o : Site) (d : ℕ) (hx : x ∈ S) (y : Site) :
    ∑ a : Direction o d k S, vector a x * vector a y = entry o d k x y := by
  classical
  let C : Tile o d S := ⟨cell o d x,mem_image_of_mem _ hx⟩
  rw [Fintype.sum_sigma, sum_eq_single C]
  · rfl
  · intro D _ hD
    have hx' : x ∉ D.val := fun h => hD (Subtype.ext (tile_at D h).symm)
    exact sum_eq_zero fun i _ => mul_eq_zero_of_left (coord_zero hx' i) _
  · simp

theorem frame (h : Low o d k b (entry o d k)) (hS : ∀ x ∈ S, cell o d x ⊆ S) :
    ∃ (n : ℕ) (v : Fin n → Site → ℝ), Frame o d b (entry o d k) S n v := by
  have dot (C : Tile o d S) (i j : Index k C.val) :
      ∑ x ∈ S, coord k C.val i x * coord k C.val j x = if i = j then 1 else 0 := by
    have hs : C.val ⊆ S := by
      obtain ⟨z,hz,he⟩ := mem_image.mp C.property
      rw [← he]
      exact hS z hz
    refine (sum_subset hs ?_).symm.trans (coord_dot i j)
    intro x _ hx
    rw [coord_zero hx i, zero_mul]
  refine frame_of_coordinates (v := vector (o := o) (d := d) (k := k) (S := S)) h
    vector_support ?_ ?_ (fun _ hx y _ => vector_kernel k o d hx y)
  · rintro ⟨C,i⟩
    simpa only [vector, sq, ite_true] using dot C i i
  · rintro ⟨C,i⟩ ⟨D,j⟩ hij
    by_cases hCD : C = D
    · subst D
      exact (dot C i j).trans (ite_eq_right fun e => hij (congrArg (Sigma.mk C) e))
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ C.val
    · have hx' : x ∉ D.val :=
        fun h' => hCD (Subtype.ext ((tile_at C hx).symm.trans (tile_at D h')))
      exact mul_eq_zero_of_right _ (coord_zero hx' j)
    · exact mul_eq_zero_of_left (coord_zero hx i) _

theorem resolution (hk : 1 ≤ k) (hb : cost k ≤ b) : Resolution k b := fun o d hd =>
  ⟨entry o d k,low o hd hk hb,fun _ hS => frame (low o hd hk hb) hS⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection
end
