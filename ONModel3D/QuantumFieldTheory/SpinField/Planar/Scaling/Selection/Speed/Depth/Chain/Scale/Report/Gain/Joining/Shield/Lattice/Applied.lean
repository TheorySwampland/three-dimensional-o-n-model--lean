module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Frozen
import Mathlib.Tactic.Linarith

/-! Apply the same prices, calibrated corrections and retained phase
observations on the diagonal experiment. No observation uses a
second choice of microscopic sample. -/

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

open Experiment (Capacity Installed)
open Meet.Terminal (rule)
open Calibration (Adjustment)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M l₀ : ℕ} {K₀ : Channel (Stress.Fixed.Construction.Mesh.Root.Block.width m) B}
    {hc : Meet.Mixing.Interior K₀} {F H α : ℝ} {adj : Adjustment B E m l₀}
    {a₀ : Capacity hc F α H} {q : Law B}

set_option maxHeartbeats 1600000 in
theorem apply_panel (hν : IsFreeBoundaryState betaChi ν)
    (hd : ∀ᶠ n in atTop, Tendsto (fun i => d₀ (n,i)) atTop atTop)
    (hp : Panel ν L₀ β ρ κ δ outer₀ decoder σ₀ h₀ ht d₀ p x₀)
    (τ : Balance.Track B ρ J b₀ G)
    (hd' : Disclosure (b₀ ∘ Prod.snd) s) (hs : Canonical B ρ J s)
    (g : Menu ν m s.length δ χ c)
    (a : Installed a₀ adj q β M (atTop : Filter ℕ))
    (hr : ρ.kernel = rule hc 0)
    (hκ : 0 < κ₁) (hu : κ₁ ≤ 1) (hk : ∀ w y, κ₁ ≤ (ρ.kernel w).mass y/2)
    (hf : F*α ≤ g.allowance * κ₁) (hb : 2*(D₀*|t'|) ≤ g.allowance)
    (hw : g.Tested (s := s) ρ a.rules outer₀ decoder h₀ ht d₀ p) :
    Profile.Trimmed (Pixels.samples p σ₀ h₀ ht S d₀) x₀ F₀ hν τ a.lift.rules s
      g.minimum g.speed g.multiplier := by
  exact g.trimmed x₀ (complete p σ₀ h₀ ht)
    (prices p σ₀ h₀ ht g a hr hk hf hb)
    (collected hν τ g hd' hs hd hp hκ hu (fun w y => by linarith only [hκ,hk w y]) hw)

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
