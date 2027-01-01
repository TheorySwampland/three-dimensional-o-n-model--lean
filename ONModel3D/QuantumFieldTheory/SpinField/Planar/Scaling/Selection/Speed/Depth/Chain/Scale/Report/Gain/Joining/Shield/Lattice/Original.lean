module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Priced

/-! On a ready chart the same sensor estimates apply below the price
layer and on the restored reference. The raw terminal query uses
the actual sampling kernel of the expanded layout. -/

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

variable (f : Source rows y₀ h v R o σ)
    (τ : Balance.Track B ρ J b₀ G) (price : PricesAt B m Z)
    (hν : IsFreeBoundaryState betaChi ν)
    (d : ℕ) (mask : Issue L s.length → Prop)

include f in
theorem raw (hu : u.val = .inl p₀) (ht : 16 ≤ t₀) (ht' : t₀ ≤ R)
    (hp : BasePrice ν δ₀ A c) (hd : δ ≤ δ₀) (hh : 0 < θ) :
    (∫ x, ((f.scene.dossier d mask u).probe σ b₀ s (rows.restart τ price k hν).base).hit θ x
      ∂(rows.restart τ price k hν).base.law) ≤ 8/θ*(A*(1+(t₀:ℝ))^2*exp (-(c*t₀))) := by
  have hw := f.scene.all_slots u.property le_rfl
  rw [hu] at hw
  exact f.scene.terminal_hit τ price k hν hu d mask ht ht' (pixelSite f.leaf)
    (pixelSite_slot f.leaf) (pixelSite_inj f.leaf) f.sensor hw hp y₀.chain.base hd hh

variable [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 L.region × L.State B U) (Pattern 2 L.region × L.State B U)]

theorem price_at (hc : Disclosure (b₀ ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (hp : Grade.Price ν δ₀ A c) (hA : 0 < A) (hd : δ ≤ δ₀)
    (hu : u.val = .inr (t,stage)) (ht : 16 ≤ t₀) (h₁ : t₀ ≤ r₀)
    (h₂ : r₀ ≤ R) (hh : 0 < θ) :
    let q := f.scene.dossier d mask u
    let W := patch L y₀.scale (source u.val) r₀
    Cheap (Inner.probe q σ b₀ ((restore rows ∅ ρ.kernel).restart τ price k hν).base W)
      θ A c t₀ ∧ (t.val.1 ≤ k →
    Cheap (Inner.probe q σ b₀ (rows.restart τ price k hν).base W) θ A c t₀) := by
  have hi := u.property.1
  rw [hu] at hi
  have hv : t.val.1 ≤ h := Nat.le_of_succ_le_succ hi
  exact ⟨f.scene.read d mask τ price k hν hc hs hp hA hd y₀.chain
    (hv.trans f.height) hu (f.nodes _ hv) (f.restored _ hv) ht h₁ h₂ hh,
    fun hj => f.scene.read d mask τ price k hν hc hs hp hA hd y₀.chain
      (hv.trans f.height) hu (f.nodes _ hv) (f.original _ hj) ht h₁ h₂ hh⟩

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
