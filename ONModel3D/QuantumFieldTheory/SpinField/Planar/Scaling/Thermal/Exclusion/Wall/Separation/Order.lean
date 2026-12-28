module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Tilt

/-! Two opposite one-sided tilts commute. Each insertion is on
the side resampled by its own operator, and both control sets lie
in the overlap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {X Y Z : Reading} {A B J K E : Set Site}

theorem average_factor (J : Set Site) (X : Reading) (hy : DependsOn Y A) (σ : Spin) :
    average A J (fun τ => Y τ * X τ) σ = Y σ * average A J X σ := by
  unfold average
  simp_rw [paste_left A hy]
  exact integral_const_mul _ _

theorem average_divide (J : Set Site) (X : Reading) (hy : DependsOn Y A) (σ : Spin) :
    average A J (fun τ => X τ / Y τ) σ = average A J X σ / Y σ := by
  unfold average
  simp_rw [paste_left A hy]
  exact integral_div _ _

private theorem tilt_twice (hy : DependsOn Y B) (hz : DependsOn Z A) (hk : K ⊆ A)
    (J : Set Site) (X : Reading) (σ : Spin) :
    tilt A J Y (tilt B K Z X) σ =
      average A J (average B K (fun τ => Y τ * (Z τ * X τ))) σ /
        average B K Z σ / average A J Y σ := by
  have hm := (average_scope B K hz).mono (Set.union_subset Set.inter_subset_left hk)
  have he : (fun τ => Y τ * tilt B K Z X τ) =
      fun τ => average B K (fun η => Y η * (Z η * X η)) τ / average B K Z τ := by
    funext τ
    rw [average_factor K _ hy,mul_div_assoc]
    rfl
  rw [tilt,he,average_divide _ _ hm]

theorem tilt_commute (hx : Valid X) (hy : Valid Y) (hz : Valid Z)
    (hs : DependsOn X E) (hd : E ⊆ A ∪ B)
    (hu : DependsOn Y B) (hv : DependsOn Z A) (hj : J ⊆ B) (hk : K ⊆ A) (σ : Spin) :
    tilt A J Y (tilt B K Z X) σ = tilt B K Z (tilt A J Y X) σ := by
  have he : DependsOn (fun τ => Y τ * (Z τ * X τ)) (A ∪ B) := by
    intro τ ζ h
    dsimp only
    rw [(hu.mono Set.subset_union_right) h,(hv.mono Set.subset_union_left) h,(hs.mono hd) h]
  have ht : (fun τ => Z τ * (Y τ * X τ)) = (fun τ => Y τ * (Z τ * X τ)) :=
    funext fun _ => mul_left_comm ..
  rw [tilt_twice hu hv hk,tilt_twice hv hu hj,ht,
    average_commute (hy.mul (hz.mul hx)) he (Set.union_comm A B).le hk hj,
    div_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
