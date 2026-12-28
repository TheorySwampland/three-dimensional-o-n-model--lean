module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cascade

/-! Two nested holes on the same planar patch. In the law of
the larger redraw, the smaller redraw is self-adjoint on tests
of the observed table. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {D L B H J K : Set Site} {X Y : Reading}

structure Layer (D L B H J K : Set Site) : Prop where
  table : D = L ∪ B
  retain : B ⊆ H
  inside : L ∩ H = J
  outside : L ∩ B = K

namespace Layer

variable (r : Layer D L B H J K)

include r

theorem patch : L ⊆ D := r.table.symm ▸ Set.subset_union_left

theorem remote : B ⊆ D := r.table.symm ▸ Set.subset_union_right

theorem collar : K ⊆ J := by
  rw [← r.outside,← r.inside]
  exact Set.inter_subset_inter_right _ r.retain

theorem ring : J ⊆ H := r.inside ▸ Set.inter_subset_right

theorem core : J ⊆ L := r.inside ▸ Set.inter_subset_left

theorem scope (hd : DependsOn X D) : DependsOn (average H J X) D :=
  (average_scope H J hd).mono (Set.union_subset Set.inter_subset_left (r.core.trans r.patch))

theorem reset (hx : Valid X) (hd : DependsOn X D) :
    (∫ σ, X σ ∂replaced B K) = ∫ σ, average H J X σ ∂replaced B K := by
  apply double_redraw r.retain r.collar _ _ hx hd
  · rw [← r.outside]
    exact Set.inter_subset_inter_left _ r.core
  rw [r.table,← r.inside]
  rintro x ⟨hx,hx'⟩
  exact hx.elim (fun h => .inr ⟨h,hx'⟩) Or.inl

private theorem multiply (hx : Valid X) (hy : Valid Y) (hd : DependsOn X D)
    (he : DependsOn Y D) :
    (∫ σ, average H J X σ * Y σ ∂replaced B K) =
      ∫ σ, average H J X σ * average H J Y σ ∂replaced B K := by
  have hv := (average_valid H J hx).mul hy
  have hs : DependsOn (fun σ => average H J X σ * Y σ) D :=
    fun _ _ h => congrArg₂ (· * ·) (r.scope hd h) (he h)
  rw [r.reset hv hs]
  exact integral_congr_ae (.of_forall fun σ => average_factor J Y (average_on r.ring X) σ)

theorem exchange (hx : Valid X) (hy : Valid Y) (hd : DependsOn X D)
    (he : DependsOn Y D) :
    (∫ σ, X σ * average H J Y σ ∂replaced B K) =
      ∫ σ, average H J X σ * Y σ ∂replaced B K := by
  rw [r.multiply hx hy hd he]
  simp_rw [mul_comm (X _),mul_comm (average H J X _)]
  exact r.multiply hy hx he hd

theorem inner_loss (hx : Valid X) (hy : Valid Y) (hl : DependsOn X L)
    (hm : DependsOn Y L) :
    loss (replaced B K) (average H J X) Y = loss vacuum (predictOld J X) Y := by
  have hs : DependsOn (average H J X) L :=
    (average_scope H J hl).mono (Set.union_subset Set.inter_subset_left r.core)
  rw [loss,redrawn r.outside.le ((average_valid H J hx).gap hy) (gap_on hs hm)]
  refine integral_congr_ae ?_
  have he : ∀ᵐ σ ∂vacuum, ∀ᵐ τ ∂redraw J σ, X (paste H (σ,τ)) = X τ :=
    Measure.ae_ae_of_ae_compProd (pasted_right r.inside.le hl)
  filter_upwards [he] with σ hσ
  exact congrArg (fun z => |z - Y σ|) (integral_congr_ae hσ)

end Layer
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
