module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Seal.Freeze
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Erase.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Region.Record
import Mathlib.Tactic.FieldSimp

/-! Fill the hidden ring with the same angles in both laws. The
conditional density on that ring is identical in the two ratios
because every neighbour was retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Surface (InRegion inRegion_of_gibbs updates_iff)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2
local notation "Law" => ProbabilityMeasure (SpinConfiguration 2)

variable {ν π : Law} {A B D : Finset Site}

theorem freeze_balance (hν : InRegion betaChi (A ∪ D) ν) (hπ : InRegion betaChi (B ∪ D) π)
    (hA : Disjoint A D) (hB : Disjoint B D) (h : B ⊆ A)
    (hn : neighborhood D ⊆ B ∪ D) (σ : Ω) :
    density ν A σ / density π B σ =
      density ν (A ∪ D) (frozen D σ) / density π (B ∪ D) (frozen D σ) := by
  have hb : neighborhood D ⊆ D ∪ B := hn.trans (by rw [union_comm])
  have ha := hb.trans (union_subset_union (Subset.refl _) h)
  unfold density
  rw [density_step hν subset_union_right subset_union_left hA ha,
    density_step hπ subset_union_right subset_union_left hB hb,frozen_read hA,
    frozen_read hB,mul_div_mul_left _ _ (conditionalDensity_pos ..).ne']

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {o : Site} {t h m : ℕ} {Y : Finset Site}

local notation "I" => core o t
local notation "J" => planeRecord o t
local notation "U" => wall o (8*t)
local notation "W" => wall o (24*t)
local notation "M" => hidden o t
local notation "D₀" => ring o t
local notation "V" => exteriorRecord o t h m Y
local notation "π₀" => Recovery.Block.Compact.Cut.law (collar o t)

section
variable (a : PhysicalRegion o t) (r : RecordRegion o t h m Y)

include a r in
theorem seal_balance (hν : IsFreeBoundaryState betaChi ν) (σ : Ω) :
    density ν (I ∪ V) σ / density π₀ (J ∪ W ∪ U) σ =
      frozenKernel I M σ * density ν (V ∪ M) (frozen M σ) /
        density π₀ (zone o t) (frozen M σ) := by
  have hi : Disjoint I M :=
    a.core_disjoint.mono_right (hidden_subset_ring.trans subset_union_left)
  have hD : Disjoint (I ∪ V) M := disjoint_union_left.mpr ⟨hi,r.hidden_disjoint.symm⟩
  have hT : (J ∪ W ∪ U) ⊆ I ∪ V := union_subset
    ((union_subset r.plane_inside r.outer_inside).trans subset_union_right)
    (a.inner_inside.trans subset_union_left)
  have hu : InRegion betaChi ((J ∪ W ∪ U) ∪ M) π₀ := a.zone_eq ▸ a.updates
  have hn : neighborhood M ⊆ (J ∪ W ∪ U) ∪ M := a.zone_eq ▸ a.hidden_neighbors
  have hL := inRegion_of_gibbs (free_isGibbs hν)
  rw [freeze_balance (hL _) hu hD a.hidden_disjoint.symm hT hn,
    ← a.zone_eq,show I ∪ V ∪ M = V ∪ M ∪ I by ac_rfl]
  have hd : Disjoint (V ∪ M) I := disjoint_union_left.mpr ⟨r.core_disjoint.symm,hi.symm⟩
  have hN : neighborhood I ⊆ I ∪ (V ∪ M) := by
    refine a.core_neighbors.trans (union_subset_union (Subset.refl _) ?_)
    rw [a.ring_eq]
    exact union_subset_union r.plane_inside (Subset.refl _)
  unfold density frozenKernel
  rw [density_step (hL (V ∪ M ∪ I)) subset_union_right subset_union_left hd hN,
    frozen_read hi]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
