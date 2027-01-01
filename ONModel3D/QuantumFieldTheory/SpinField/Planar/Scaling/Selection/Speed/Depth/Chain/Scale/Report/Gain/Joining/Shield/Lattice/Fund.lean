module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Single
import Mathlib.Tactic.Positivity

/-! The deterministic price bound, row bound and finite weighted
tables suffice for the whole family of query comparisons. -/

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

def budgetAt (m d R : ℕ) (ε : ℝ) := min 1 (allowance (2*slots m d R) (ε/32))

theorem budget_pos (m d R : ℕ) (he : 0 < ε) : 0 < budgetAt m d R ε :=
  lt_min zero_lt_one (allowance_pos _ (by positivity))

structure Funding (ρ : Tier.Route B (Word B m)) (rows : Rows L B)
    (price : PricesAt B m Z) (k d R : ℕ) (ε : ℝ) : Prop where
  unpriced : Unpriced ρ rows k
  small : Frontier.Letter.Physical.Small ρ rows univ (budgetAt m d R ε)
  cost : ∀ z : ↥Z, ∀ y, price.factor z y ∈ Set.Icc
    (exp (-budgetAt m d R ε)) (exp (budgetAt m d R ε))

structure Fund (f : Source rows y₀ h v R o σ) (hν : IsFreeBoundaryState betaChi ν)
    (τ : Balance.Track B ρ J b₀ G) (price : PricesAt B m Z)
    (mask : Issue L s.length → Prop) (D : Frontier.Layout (Query L s.length y₀.scale (h+1) v R o))
    (d r₀ : ℕ) (c ε χ : ℝ) : Prop where
  priceBound : Funding ρ rows price k d R ε
  rate : 0 ≤ c
  leakage : 0 ≤ χ
  depth : 0 < d
  large : r₀ ≤ R
  order : f.scene.Order mask D
  pivot : D.pivot = h+1-k
  last : D.last = h+1+1-d
  sites : ∀ z ∈ Z, (k+1,z) ∈ L.nodes
  tables : Tables (s := s) hν τ rows price (f.scene.room d order large)
    (order.epoch_at pivot last depth) sites c ε χ

namespace Fund

variable (a₀ : Fund (s := s) f hν τ price mask D d r₀ c ε χ)

include a₀

theorem low (hu : D.pivot ≤ D.level u) : L.level (source u.val) ≤ k+1 := by
  rw [a₀.pivot,a₀.order.rank,epoch] at hu
  have ht := u.property.1
  omega

theorem priced :
    Layer.Spot.Priced (s := s) (f.scene.dossier d mask) D
      (Sensor.bias σ rows τ price hν a₀.sites) ν (rows.book τ)
      (rows.restart τ price k hν).weight (rows.restart τ price k hν).base where
  tilted := Sensor.carries σ rows τ price hν a₀.sites
  base := Sensor.base rows τ price hν k
  scalar _ _ := rfl
  lower i hi := by
    refine disjoint_left.mpr fun j hj hk => ?_
    obtain ⟨z,_,rfl⟩ := mem_map.mp hj
    exact (Nat.not_succ_le_self (k+1)) ((forest_level hk).trans (a₀.low hi))

end Fund

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
