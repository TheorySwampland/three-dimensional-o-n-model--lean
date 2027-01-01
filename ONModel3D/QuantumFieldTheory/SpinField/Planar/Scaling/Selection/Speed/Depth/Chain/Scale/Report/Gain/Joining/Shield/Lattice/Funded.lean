module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Neutrality

/-! The physical table comparison and the chosen depth grant together
supply the two sparse lists and every first comparison. This
concludes the actual annular estimate. -/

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
abbrev stateFintype (L : Layout m) (B U : Type) [Fintype B] [Fintype U] :
    Fintype (L.State B U) := inferInstance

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

open Scene (Estimates marked planAt)
open Layer (Target)
variable [MeasurableSpace.CountableOrCountablyGenerated
  (Pattern 2 L.region × L.State B U) (Pattern 2 L.region × L.State B U)]
    {m₀ V W M i₀ : ℕ} {q₀ : ℝ}

set_option maxHeartbeats 900000 in
theorem Fund.estimates (a₀ : Fund (s := s) f hν τ price mask D d r₀ c ε χ)
    (hc : Disclosure (b₀ ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (ch : Charge ν δ R θ ε)
    (hg : Grant ν r₀ (loss c) χ ε q₀ ((1/2:ℝ)^Z.card) ((3/2:ℝ)^Z.card) M W V N)
    (hm : D.pivot = M) (hw : D.width = W) (hl : N ≤ D.last)
    (hv : ∀ I : Finset (Query L s.length y₀.scale (h+1) v R o), (I.filter fun i => D.level i < D.pivot).card ≤ V) :
    Estimates (s := s) (f.scene.dossier d mask) σ b₀ D
      (rows.restart τ price k hν).weight (rows.restart τ price k hν).base θ ε q₀ := by
  let volume := rows.restart τ price k hν
  let q := f.scene.dossier d mask
  let w := Layer.Spot.reweight D (L := L) volume.weight volume.base
  have hu := a₀.screening hc hs ch
  have h (C : Query L s.length y₀.scale (h+1) v R o →
      Finset (Finset (Query L s.length y₀.scale (h+1) v R o))) :=
    hg volume (L := D) (P := probes σ b₀ s q w) (θ := θ) (d := d)
      (Y := L.State B U) (f := Room.report q σ b₀ w) C rfl rfl hm hw hl hv hu
  exact ⟨⟨_,_,(h (fun _ => ∅)).1⟩,fun C => (h C).2,a₀.first hc hs ch⟩

variable {e v₀ : ℕ} {Q₀ : Ports (L.State B U)}
    {f₀ : Source rows y₀ h v R (axis 1 z) σ}

theorem deep_convert {X : Type} {a b : Fintype X} {p : X → ℝ} {Q : Ports X}
    {e v : ℕ} {r : ℝ} (h : @Joining.Deep X a p Q z e v r) : @Joining.Deep X b p Q z e v r := by
  cases Subsingleton.elim a b
  exact @h

set_option maxHeartbeats 1000000 in
theorem actual (g : Menu ν m s.length δ χ c)
    (f₀ : Source rows y₀ (k+1+i₀) v g.R (axis 1 z) σ)
    (t : Target L b₀ s (k+1+i₀) (Trace.window v z) Q₀) (ht : t.Outer)
    (hc : Disclosure (b₀ ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (he : 9*e ≤ 8*v) (hv : g.minimum ≤ v) (hk : g.bound i₀ v Z.card ≤ k)
    (ha : Fund (s := s) f₀ hν τ price (marked t.mask)
      (f₀.scene.planAt g.step (marked t.mask) k g.d) g.d g.r₀ c g.error χ) :
    Joining.Deep (X := L.State B U) (rows.restart τ price k hν).experiment.mass Q₀ z e v
      (Projection.costAt g.speed g.multiplier v) := by
  let D := f₀.scene.planAt g.step (marked t.mask) k g.d
  have hm : D.pivot = i₀+2 := by
    change k+1+i₀+1-k = _
    omega
  have hl : g.threshold i₀ v Z.card ≤ D.last := by
    change _ ≤ k+1+i₀+1+1-g.d
    unfold Menu.bound at hk
    omega
  have hu := ha.estimates hc hs g.read (g.grant_at i₀ v Z.card)
    hm rfl hl (ha.order.count hm.le)
  have h₁ : IsProbabilityMeasure (Raw.Weight.law (Λ := L.region) (W := L.State B U) (rows.restart τ price k hν).weight) :=
    (rows.restart τ price k hν).weight_prob
  have h₂ : IsProbabilityMeasure (Raw.Weight.law (Λ := L.region) (W := L.State B U) (rows.restart τ price k hν).base) :=
    (rows.restart τ price k hν).base_prob
  intro X₂ Y₂ Z₂ _ f₂ a₂ g₂ h₃
  refine deep_convert (a := stateFintype L B U) (Q := Q₀) (z := z) (e := e) (v := v)
    (p := (rows.restart τ price k hν).experiment.mass)
    (r := Projection.costAt g.speed g.multiplier v) ?_ f₂ a₂ g₂ h₃
  intro X₁ Y₁ Z₁ _ f₁ a₁ g₁ h₁
  exact f₀.scene.estimate (s := s) (ℓ := y₀.scale) (h := k+1+i₀) (z := z)
    (e := e) (β := g.b) (δ := g.s) (d := g.d) (m₀ := g.m₀) (α := g.α) (μ := (rows.restart τ price k hν).weight)
    (ν := (rows.restart τ price k hν).base) (k := k) t ht g.step g.jump hc hν
    (Sensor.feeds rows τ f₀.reads)
    (Sensor.neutrality rows τ price hν σ ha.sites (by omega : k+2 ≤ k+1+i₀+1))
    ha.priced hu he (g.ample_test hv) f₁ a₁ g₁ h₁

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
