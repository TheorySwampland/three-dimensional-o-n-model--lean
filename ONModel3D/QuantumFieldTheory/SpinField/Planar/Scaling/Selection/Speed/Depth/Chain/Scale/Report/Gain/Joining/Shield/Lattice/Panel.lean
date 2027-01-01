module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Screened
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Trimmed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Panel

/-! Use the fixed-height limit and the full prior of the same physical
sample. The intermediate cutoff may grow with the outer chart but
is fixed while taking each microscopic limit. -/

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


open Layer (Target Room)
open Scene (marked)
open Frontier.Letter.Physical (Epoch Tables stopDecidable)
attribute [local instance 2000] stopDecidable

variable {χ : ℝ} {i₀ e : ℕ}
namespace Menu

open Frontier.Letter.Physical.TreeLaw (Rules)
open Frontier.Letter.Physical.TreeLaw (charts chartPrice topRule)
open Frontier.Letter.Physical.Window (region)
open Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open Experiment (Pixels)
open Experiment.Reading (InnerLimit regroup)
open Filter
open scoped Topology

variable {T₀ : Tilt (Word B m)} {δ' D₀ t' : ℝ}
    {Q : FieldLaw 2} {U₀ : Reference.Sensor (Field 2) B}
    {g : Menu ν m s.length δ χ c}

open Translation.Placement
open Recovery.Letter.Restart.Symmetry (Group3)
open Experiment.Reading (Panel groupedReader)
open Frontier.Letter.Physical.TreeLaw (areas)
open Frontier.Letter.Physical.Cut (cutoff)

variable {β : Group3 →* Equiv.Perm B} {W : Reader B} {Δ : ℝ}
    {T : ℕ → Tilt (Word B m)} {S : ℕ → ℕ} {d₀ : ℕ × ℕ → ℕ}
    {outer₀ : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone}
    {decoder : Decoder Index B} {σ₀ : SpinConfiguration 2}
    {h₀ : ∀ n, (T n).Disk δ' D₀} {ht : |t'| < δ'}
    {p : ℕ × ℕ → Pixels B} {x₀ : ∀ j, Profile ν ρ κ δ (d₀ j)}
    {K : ℕ → Rules B m} {L₀ : ℕ} {κ₁ : ℝ}

local notation "F₀" => (atTop.curry atTop : Filter (ℕ × ℕ))

def Tested (g : Menu ν m s.length δ χ c)
    (ρ : Tier.Route B (Word B m)) (K : ℕ → Rules B m)
    (outer₀ : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone)
    (decoder : Decoder Index B) (h₀ : ∀ n, (T n).Disk δ' D₀) (ht : |t'| < δ')
    (d₀ : ℕ × ℕ → ℕ) (p : ℕ × ℕ → Pixels B) : Prop :=
  ∀ i z v, g.minimum ≤ v → ∀ᶠ n in atTop, ∀ a : ℕ,
    2*g.volume i v ≤ a → (3:ℝ)^((T n).zone ∪ box (S n)).card ≤ c * exp a →
    let j := 2*g.width*a+g.d
    ∀ᶠ l in atTop, g.checks (s := s) ρ.kernel (K n) (h₀ n) ht (S n) n
      (Translation.Placement.finer Δ m (j+2) (outer₀ n) decoder) Q (d₀ (n,l)) j a v i z
      (areas (fun l => p (n,l)) (S n) (fun l => d₀ (n,l)) (T n) l)

theorem generated_chart {Λ : Finset Site} {W : Type} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] :
    MeasurableSpace.CountableOrCountablyGenerated (Pattern 2 Λ × W) (Pattern 2 Λ × W) := by
  have : StandardBorelSpace (Pattern 2 Λ × W) :=
    @StandardBorelSpace.prod (Pattern 2 Λ) _ W _ (inferInstanceAs (StandardBorelSpace (Pattern 2 Λ)))
      (inferInstanceAs (StandardBorelSpace W))
  exact ⟨.inr inferInstance⟩

set_option maxHeartbeats 2200000 in
theorem Screened.record {a : Sample B m} {x : Profile ν ρ κ δ a.depth}
    {D : Rules B m} (h : g.Screened (s := s) (a.layout.grow (a.depth+1))
      (a.restart ρ.kernel D).rows τ a.prices.atLayer hν a.depth i₀ v z)
    (hc : Disclosure (b₀ ∘ Prod.snd) s) (hs : Canonical B ρ J s) (hv : g.minimum ≤ v)
    (f : Source (L := a.layout.grow (a.depth+1)) (a.restart ρ.kernel D).rows
      x (a.depth+1+i₀) v g.R (axis 1 z) a.readers.pins)
    (ha : Source.Funding (L := a.layout.grow (a.depth+1)) ρ
      (a.restart ρ.kernel D).rows a.prices.atLayer a.depth g.d g.R g.error)
    (hh : g.bound i₀ v a.layout.leaf.card ≤ a.depth)
    (P : Ports ((a.layout.grow (a.depth+1)).State B U))
    (t : Target (a.layout.grow (a.depth+1)) b₀ s (a.depth+1+i₀) (Trace.window v z) P)
    (ht : t.Outer) (e : ℕ) (he : 9*e ≤ 8*v) :
    Joining.Deep ((a.restart ρ.kernel D).volume τ a.prices hν).experiment.mass
      P z e v (Projection.costAt g.speed g.multiplier v) := by
  have := generated_chart (Λ := (a.layout.grow (a.depth+1)).region)
    (W := (a.layout.grow (a.depth+1)).State B U)
  have hw : Joining.Deep (X := (a.layout.grow (a.depth+1)).State B U)
      ((a.restart ρ.kernel D).rows.restart τ a.prices.atLayer a.depth hν).experiment.mass
      P z e v (Projection.costAt g.speed g.multiplier v) :=
    Source.along (L := a.layout.grow (a.depth+1)) (B := B) (U := U) (τ := τ) (y₀ := x)
      (s := s) (i₀ := i₀) (price := a.prices.atLayer) (Z := a.layout.leaf) g f t ht hc hs he hv hh
      (h.fund ha f _ (fun z hz => (a.layout.priced a.depth z).mpr hz))
  intro X₁ Y₁ Z₁ _ f₁ a₁ g₁ h₁
  exact Source.deep_convert (p := ((a.restart ρ.kernel D).volume τ a.prices hν).experiment.mass)
    (Q := P) (z := z) (e := e) (v := v) (r := Projection.costAt g.speed g.multiplier v)
    hw f₁ a₁ g₁ h₁

set_option maxHeartbeats 2200000 in
theorem collected (hν : IsFreeBoundaryState betaChi ν) (τ : Balance.Track B ρ J b₀ G)
    (g : Menu ν m s.length δ χ c)
    (hc : Disclosure (b₀ ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (hd : ∀ᶠ n in atTop, Tendsto (fun i => d₀ (n,i)) atTop atTop)
    (hp : Panel ν L₀ β ρ κ δ outer₀ decoder σ₀ h₀ ht d₀ p x₀)
    (hκ : 0 < κ₁) (hu : κ₁ ≤ 1) (hk : ∀ w y, κ₁ ≤ (ρ.kernel w).mass y)
    (hw : g.Tested (s := s) ρ K outer₀ decoder h₀ ht d₀ p) :
    g.Recorded (s := s) (Pixels.samples p σ₀ h₀ ht S d₀) F₀ x₀ hν τ (fun j => K j.1) := by
  intro i z v hv
  apply eventually_curry_iff.mpr
  filter_upwards [hp.inner,hp.full,hd,hw i z v hv] with n hi hf hh h
  obtain ⟨a,ha,hb⟩ := cutoff ((T n).zone ∪ box (S n)).card (g.volume i v) g.cost
  let j := 2*g.width*a+g.d
  have hr := hi j
  have he : Pixels.rawSites m ((T n).zone ∪ box (S n)) j =
      ((charts (T n) (S n) n).grow (j+1)).leaf :=
    Pixels.leaves (L := charts (T n) (S n) 0) (R := charts (T n) (S n) n) rfl _
  rw [he] at hr
  have hx := screened (s := s) (T₀ := T n) (fun l => p (n,l)) σ₀ (h₀ n) ht
    (R := S n) (N := n) (fun l => d₀ (n,l)) (K n) hν τ g hh hr hf
    hκ hu hk ha hb le_rfl (h a ha hb)
  refine hx.mono fun l hl => ?_
  exact Screened.record (a := Pixels.samples p σ₀ h₀ ht S d₀ (n,l)) (x := x₀ (n,l))
    (D := K n) hl hc hs hv

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
