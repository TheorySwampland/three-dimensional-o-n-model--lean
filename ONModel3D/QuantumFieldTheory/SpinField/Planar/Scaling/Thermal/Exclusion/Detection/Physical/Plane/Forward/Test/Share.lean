module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Report

/-! The normalized mean in one report cell. Its integral against
any test of the ring is forced by the cell weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

variable {L B K : Set Site} {U X Y : Reading}

def share (L B K : Set Site) (U X : Reading) (σ : Patch.Spin) :=
  average B K (fun τ => predictOld L U τ * X τ) σ / supply L B K U σ

theorem share_valid (L B K : Set Site) (hu : Valid U) (hx : Valid X) :
    Valid (share L B K U X) := by
  have hv := average_valid B K ((predictOld_valid L hu).mul hx)
  have hw := supply_valid L B K hu
  refine ⟨hv.1.div hw.1,fun σ => ⟨div_nonneg (hv.2 σ).1 (hw.2 σ).1,?_⟩⟩
  rcases (hw.2 σ).1.eq_or_lt with he | he
  · rw [share,← he,div_zero]
    exact zero_le_one
  exact (div_le_one he).mpr (numerator_le _ _ _ hu hx σ)

theorem share_on (hk : L ∩ B = K) (U : Reading) (hx : DependsOn X L) :
    DependsOn (share L B K U X) K := by
  have hd : DependsOn (fun τ => predictOld L U τ * X τ) L :=
    fun _ _ h => congrArg₂ (· * ·) (predictOld_on L U h) (hx h)
  have he := (average_scope B K hd).mono (Set.union_subset hk.le Set.Subset.rfl)
  exact fun _ _ h => congrArg₂ (· / ·) (he h) (supply_on hk U h)

theorem share_mul (L B K : Set Site) (hu : Valid U) (hx : Valid X) (σ : Patch.Spin) :
    supply L B K U σ * share L B K U X σ =
      average B K (fun τ => predictOld L U τ * X τ) σ := by
  unfold share
  by_cases h : supply L B K U σ = 0
  · rw [h,zero_mul]
    exact le_antisymm ((average_valid _ _ ((predictOld_valid _ hu).mul hx)).2 σ).1
      ((numerator_le _ _ _ hu hx σ).trans_eq h)
  exact mul_div_cancel₀ _ h

theorem share_pair (hk : L ∩ B = K) (hu : Valid U) (hx : Valid X) (hy : Valid Y)
    (hl : DependsOn X L) (hd : DependsOn Y K) :
    (∫ σ, U σ * (share L B K U X σ * Y σ) ∂vacuum) =
      ∫ σ, U σ * (X σ * Y σ) ∂vacuum := by
  have hyL := hd.mono (hk.ge.trans Set.inter_subset_left)
  have hyB := hd.mono (hk.ge.trans Set.inter_subset_right)
  have hw := (share_valid L B K hu hx).mul hy
  have hK : DependsOn (fun σ => share L B K U X σ * Y σ) K :=
    fun _ _ h => congrArg₂ (· * ·) (share_on hk U hl h) (hd h)
  have hL : DependsOn (fun σ => X σ * Y σ) L :=
    fun _ _ h => congrArg₂ (· * ·) (hl h) (hyL h)
  rw [← inner_predict hu hw (hK.mono (hk.ge.trans Set.inter_subset_right)),
    ← supply_pair hk hu hw hK,← inner_predict hu (hx.mul hy) hL]
  let T := fun σ => predictOld L U σ * X σ
  have hv := hy.mul ((predictOld_valid L hu).mul hx)
  have ht : DependsOn (fun σ => Y σ * T σ) L :=
    fun _ _ h => congrArg₂ (· * ·) (hyL h)
      (congrArg₂ (· * ·) (predictOld_on L U h) (hl h))
  have he := redrawn hk.le hv ht
  rw [show replaced B K = resample vacuum B K from rfl,integral_resample _ _ _ hv] at he
  simp_rw [average_factor K _ hyB,mul_comm (Y _)] at he
  simp_rw [← mul_assoc,share_mul _ _ _ hu hx]
  exact he

theorem report_share (hk : L ∩ B = K) (hu : Valid U) (hx : Valid X) :
    (∫ σ, report L B K U X σ ∂vacuum) =
      ∫ σ, U σ * share L B K U X σ ∂vacuum := by
  have hs : DependsOn X Set.univ := fun σ τ h => congrArg X (funext fun x => h x (Set.mem_univ x))
  have hd : DependsOn (fun τ => predictOld L U τ * X τ) Set.univ :=
    fun _ _ h => congrArg₂ (· * ·) ((predictOld_on L U).mono (Set.subset_univ L) h) (hs h)
  have he := (average_scope B K hd).mono
    (Set.union_subset Set.inter_subset_right (hk.ge.trans Set.inter_subset_right))
  exact inner_predict hu (share_valid L B K hu hx) (D := B) fun _ _ h =>
    congrArg₂ (· / ·) (he h) ((supply_on hk U).mono (hk.ge.trans Set.inter_subset_right) h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
