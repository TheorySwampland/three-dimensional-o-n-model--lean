module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Masking

/-! Forget the hole. The common-plane reading of a conditional
product is the same as in the original vacuum. A restriction to a
plane event commutes with both side averages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory

variable {X : Reading} {A B E G J : Set Site} {C : Set Spin}

theorem average_mask (hc : Reads A C) (J : Set Site) (X : Reading) :
    average A J (C.indicator X) = C.indicator (average A J X) := by
  simpa only [tilt_plain] using tilt_mask hc J 1 X

theorem fork_mask (hc : Reads (A ∩ B) C) (J : Set Site) (X : Reading) :
    fork A B J (C.indicator X) = C.indicator (fork A B J X) := by
  rw [fork,fork,average_mask (hc.mono Set.inter_subset_right),
    average_mask (hc.mono Set.inter_subset_left)]

theorem fork_plane (A B G : Set Site) (X : Reading) :
    DependsOn (fork A B (band A B G) X) (A ∩ B) := by
  have ht : DependsOn X Set.univ := fun _ _ he => congrArg X (funext fun x => he x trivial)
  exact (fork_scope _ _ _ ht).mono (Set.union_subset Set.inter_subset_right Set.inter_subset_left)

theorem fork_restrict (G J : Set Site) (hc : Reads (A ∩ B) C) (hx : Valid X) :
    (∫ σ in C, X σ ∂both A B G J) =
      ∫ σ in C, fork A B (band A B G) X σ ∂both A B G J := by
  have hu := hc.indicator (fork_plane A B G X)
  rw [← integral_indicator hc.1,← integral_indicator hc.1,both,
    integral_twin _ _ _ _ (hx.mask hc.1),
    integral_twin _ _ _ _ ((fork_valid _ _ _ hx).mask hc.1),fork_fixed _ hu,fork_mask hc]

theorem fork_band (A B : Set Site) (hd : DependsOn X G) :
    DependsOn (fork A B (band A B G) X) (band A B G) := by
  refine (fork_scope A B _ hd).mono (Set.union_subset ?_ Set.Subset.rfl)
  exact (Set.inter_comm ..).le

theorem fork_kept (A B J : Set Site) (hx : Valid X) (hd : DependsOn X G) :
    (∫ σ, X σ ∂both A B G J) =
      ∫ σ, fork A B (band A B G) X σ ∂vacuum := by
  rw [both,integral_twin _ _ _ _ hx]
  exact kept _ (fork_valid _ _ _ hx) ((fork_band _ _ hd).mono Set.inter_subset_right)

theorem Division.replace (h : Division A B E G J) (hx : Valid X) (hd : DependsOn X E) :
    (∫ σ, X σ ∂resample (both A B G J) G J) = ∫ σ, X σ ∂both A B G J := by
  have he : J ⊆ G := h.ring.trans Set.inter_subset_right
  rw [integral_resample _ _ _ hx,both,integral_twin _ _ _ _ (average_valid _ _ hx),
    integral_twin _ _ _ _ hx,← h.commute_both hx hd]
  change (∫ σ, average G J (fork A B (band A B G) X) σ ∂resample vacuum G J) =
    ∫ σ, fork A B (band A B G) X σ ∂resample vacuum G J
  rw [integral_resample _ _ _ (average_valid _ _ (fork_valid _ _ _ hx)),
    integral_resample _ _ _ (fork_valid _ _ _ hx),average_fixed J (average_on he _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
