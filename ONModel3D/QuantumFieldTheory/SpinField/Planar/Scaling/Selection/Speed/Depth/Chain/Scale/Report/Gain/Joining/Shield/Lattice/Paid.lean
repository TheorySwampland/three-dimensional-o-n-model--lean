module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Fund

/-! The same local error controls every weighted and unweighted
probe. Both batches retain the actual stopping record and the
same selected reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Critical (mem_box_norm)
open Recovery.Layer.Band.Tree (combine index_iff child child_mem offset)
variable {C h : ℕ}

open Layer.Sensor (pins)

open MeasureTheory NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (Sample Profile Placed Rows PricesAt)
open Frontier.Letter.Physical (restore)

variable {B : Type} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {ρ : Tier.Route B (Word B m)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ δ : ℝ} {j k : ℕ} {rows : Rows L B} {y₀ : Profile ν ρ κ δ k}

open History (Disclosure)
open Passage.Cover (Canonical)
open Layer.Spot (Cheap probes reweight)
open Joining.Seed
open Scene (BasePrice)
open Real (exp)
open Frontier.Letter.Physical (Inner rimCost indexDecidable)
attribute [local instance 2000] indexDecidable

variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {b₀ : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {s : List (History.Stage (Word B m × U))} {mask : Issue L s.length → Prop}
    {Z : Finset Site} {τ : Balance.Track B ρ J b₀ G} {price : PricesAt B m Z}
    {hν : IsFreeBoundaryState betaChi ν}
    {δ₀ A c A₀ c₀ δ₁ θ ε : ℝ} {t₀ r₀ : ℕ}
    {u : Query L s.length y₀.scale (h+1) v R o}
    {stage : Option (Fin s.length)} {p₀ : Pixel L}

namespace Source

open Frontier.Letter.Physical (Small Unpriced allowance allowance_pos slots Tables Epoch
  Screening loss stopDecidable)
open Layer (Room)
attribute [local instance 2000] stopDecidable

variable {χ C₀ : ℝ} {f : Source rows y₀ h v R o σ}
    {D : Frontier.Layout (Query L s.length y₀.scale (h+1) v R o)}

namespace Fund

variable (a₀ : Fund (s := s) f hν τ price mask D d r₀ c ε χ)
    [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 L.region × L.State B U) (Pattern 2 L.region × L.State B U)]
    (hc : Disclosure (b₀ ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (ch : Charge ν δ R θ ε)

include a₀ hc hs ch

local notation "μ" => Growth.Private.Volume.weight (rows.restart τ price k hν)
local notation "μ₀" => Growth.Private.Volume.base (rows.restart τ price k hν)
local notation "W" => Layer.Spot.reweight D μ μ₀
local notation "q" => f.scene.dossier d mask

theorem first (i : Query L s.length y₀.scale (h+1) v R o) (hi : D.level i ≤ D.last) :
    (∫ x, (probes σ b₀ s q W i).first x ∂(W i).law) ≤ ε := by
  have ha := (a₀.order.epoch_at a₀.pivot a₀.last a₀.depth).above i hi
  unfold probes
  by_cases ht : D.level i < D.pivot
  · rw [show W i = μ from ite_eq_left ht]
    exact a₀.tables.first f.scene.positive (ℓ := y₀.scale) rfl (fun _ => rfl)
      f.scene.separate a₀.priceBound.cost (budget_pos m d R ch.error).le a₀.leakage ch.error.le
      (min_le_right _ _) a₀.priceBound.small ht hi
      (f.restored_cost τ price hν d mask hc hs ch ha) (by rw [coe_singleton]; exact Set.pairwise_singleton _ _)
  rw [show W i = μ₀ from ite_eq_right ht]
  exact f.original_cost τ price hν d mask hc hs ch (a₀.low (not_lt.mp ht)) ha

def screening : Screening (rows.restart τ price k hν) D (probes σ b₀ s q W)
    (Room.report q σ b₀ W) r₀ d θ (loss c) χ ε := by
  refine a₀.tables.screening f.scene.positive (ℓ := y₀.scale) rfl (fun _ => rfl)
    f.scene.separate a₀.priceBound.unpriced (fun _ => f.scene.fits _)
    f.reads a₀.priceBound.cost (budget_pos m d R ch.error).le a₀.rate ch.error.le
    (min_le_right _ _) ?_
  intro i hi
  unfold probes
  rw [show W i = μ₀ from ite_eq_right (not_lt.mpr hi)]
  exact f.hit τ price hν d mask hc hs ch (a₀.low hi)

end Fund

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
