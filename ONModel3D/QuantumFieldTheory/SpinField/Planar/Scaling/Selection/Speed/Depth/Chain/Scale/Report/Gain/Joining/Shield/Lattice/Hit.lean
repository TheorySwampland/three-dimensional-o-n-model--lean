module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Criterion

/-! Use the announced price for all actual unweighted hits and for
the reference comparison on either side of the price pivot. -/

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

open Frontier.Letter.Physical (baseline criterion)
variable [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 L.region × L.State B U) (Pattern 2 L.region × L.State B U)]
    (f : Source rows y₀ h v R o σ)
    (τ : Balance.Track B ρ J b₀ G) (price : PricesAt B m Z)
    (hν : IsFreeBoundaryState betaChi ν)
    (d : ℕ) (mask : Issue L s.length → Prop)
    (hc : Disclosure (b₀ ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (ch : Charge ν δ R θ ε)

include hc hs ch

theorem hit (hu : L.level (source u.val) ≤ k+1) :
    (∫ x, ((f.scene.dossier d mask u).probe σ b₀ s (rows.restart τ price k hν).base).hit θ x
      ∂(rows.restart τ price k hν).base.law) ≤ ε := by
  have ht : ch.t ≤ R := by have := ch.upper; omega
  rcases he : u.val with p|⟨t,j⟩
  · obtain ⟨δ₀,A,c,hp,hd,hh⟩ := ch.raw
    exact (f.raw τ price hν d mask he ch.lower ht hp hd ch.positive).trans hh
  rw [he] at hu
  obtain ⟨δ₀,A,c,hp,hA,hd,hh,_⟩ := ch.grade
  have hv := (f.price_at τ price hν d mask hc hs hp hA hd he ch.lower ht le_rfl ch.positive).2
    (Nat.le_of_succ_le_succ hu)
  exact hv.2.trans hh

theorem original_cost (hu : L.level (source u.val) ≤ k+1)
    (ha : (f.scene.dossier d mask u).Above a) :
    (∫ x, ((f.scene.dossier d mask u).probe σ b₀ s (rows.restart τ price k hν).base).first x
      ∂(rows.restart τ price k hν).base.law) ≤ ε := by
  have htop := ha.mothers _ (f.scene.dossier d mask u).root
  change a < L.level (source u.val) at htop
  rcases he : u.val with p|⟨t,j⟩
  · rw [he] at htop
    exact (Nat.not_lt_zero _ htop).elim
  rw [he] at hu
  obtain ⟨δ₀,A,c,hp,hA,hd,_,hh⟩ := ch.grade
  have ht : ch.t ≤ R := by have := ch.upper; omega
  have hv := (f.price_at τ price hν d mask hc hs hp hA hd he ch.lower le_rfl ht ch.positive).2
    (Nat.le_of_succ_le_succ hu)
  have h := f.scene.core mask b₀ d u ch.upper
  let W : Raw.Weight L.region (L.State B U) := (rows.restart τ price k hν).base
  have : IsProbabilityMeasure W.law := (rows.restart τ price k hν).base_prob
  have hb := h.mean (w := W) hν (Sensor.feeds rows τ f.reads) (Sensor.base rows τ price hν k)
  exact hb.trans (hv.1.trans (by linarith only [hh,ch.error]))

theorem restored_cost (ha : (f.scene.dossier d mask u).Above a) :
    baseline hν τ rows price k σ s (f.scene.dossier d mask u) ≤ ε := by
  have htop := ha.mothers _ (f.scene.dossier d mask u).root
  change a < L.level (source u.val) at htop
  rcases he : u.val with p|⟨t,j⟩
  · rw [he] at htop
    exact (Nat.not_lt_zero _ htop).elim
  obtain ⟨δ₀,A,c,hp,hA,hd,_,hh⟩ := ch.grade
  have ht : ch.t ≤ R := by have := ch.upper; omega
  have hv := (f.price_at τ price hν d mask hc hs hp hA hd he ch.lower le_rfl ht ch.positive).1
  have h := f.scene.core mask b₀ d u ch.upper
  exact (criterion (hν := hν) (t := τ) (k := k) (p := price) ha h f.reads hv.1).trans
    (by linarith only [hh])

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
