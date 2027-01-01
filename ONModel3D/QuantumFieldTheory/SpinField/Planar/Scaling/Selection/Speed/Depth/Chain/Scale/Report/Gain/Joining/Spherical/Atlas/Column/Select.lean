module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Span

/-! A basis extracted from the bounded sine projections specifies
one fixed finite list and an exact continuous section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius


open Module

abbrev Index (Q : FieldLaw 2) (Δ p : ℝ) := Fin (finrank ℝ (low Q Δ p))

variable (t : Kit X.F u Δ η)

structure Selected (t : Kit X.F u Δ η) where
  b : Basis (Index Q Δ p) ℝ L
  probes : Index Q Δ p → Σ n, Packet X t n
  reads : ∀ i, X.m.Q ((probes i).2.mass Δ) = b i

theorem available : Nonempty (Selected X t) := by
  let A : Set L := Set.range fun z : Σ n, Packet X t n => X.m.Q (z.2.mass Δ)
  have h : ⊤ ≤ Submodule.span ℝ A := fun y _ => all_mem X t y
  let b := Basis.ofSpan h
  let _ := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  have he (i : Index Q Δ p) : (b.reindex e) i ∈ A := by
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset h (Set.mem_range_self (e.symm i))
  choose probes hp using he
  exact ⟨b.reindex e,probes,hp⟩

namespace Selected

variable {X t} (c : Selected X t)

def lift : L →L[ℝ] W :=
  (c.b.constr ℝ (fun i => (c.probes i).2.mass Δ)).toContinuousLinearMap

theorem single (i : Index Q Δ p) : c.lift (c.b i) = (c.probes i).2.mass Δ :=
  c.b.constr_basis ℝ _ _

theorem project (y : L) : X.m.Q (c.lift y) = y := by
  have h := c.b.sum_repr y
  conv_lhs => rw [← h,map_sum,map_sum]
  simp only [map_smul,c.single,c.reads]
  exact h

end Selected

include t in
theorem right_inverse : ∃ J : L →L[ℝ] W, ∀ y, X.m.Q (J y) = y := by
  obtain ⟨c⟩ := available X t
  exact ⟨c.lift,c.project⟩

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
