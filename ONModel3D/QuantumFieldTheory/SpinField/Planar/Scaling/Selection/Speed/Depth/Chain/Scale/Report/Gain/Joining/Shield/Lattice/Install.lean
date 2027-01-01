module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Trimmed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Samples

/-! Use the calibrated transition bound and the actual real tilt on
the same chart. Every price and every changed row consumes at most
the announced one-box allowance. -/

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

open Filter
open Experiment (Capacity Installed Pixels)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open Calibration (Adjustment)
open Translation (Tilt)
open Frontier.Letter.Physical.TreeLaw (payment controlled installed)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M l₀ : ℕ} {K : Channel (Stress.Fixed.Construction.Mesh.Root.Block.width m) B} {β : Group3 →* Equiv.Perm B}
    {hc : Meet.Mixing.Interior K} {F H κ₁ α : ℝ} {adj : Adjustment B E m l₀}
    {a₀ : Capacity hc F α H} {q : Law B}
    {T : ℕ → Tilt (Word B m)} {δ' D₀ t' : ℝ}
    {d₀ : ℕ × ℕ → ℕ} {S : ℕ → ℕ}
    (p : ℕ × ℕ → Pixels B) (σ₀ : SpinConfiguration 2)
    (h₀ : ∀ n, (T n).Disk δ' D₀) (ht : |t'| < δ')

local notation "l" => (atTop.curry atTop : Filter (ℕ × ℕ))
local notation "x" => Pixels.samples p σ₀ h₀ ht S d₀

theorem prices (g : Menu ν m n δ χ c) (a : Installed a₀ adj q β M (atTop : Filter ℕ))
    (hr : ρ.kernel = rule hc 0) (hk : ∀ w y, κ₁ ≤ (ρ.kernel w).mass y/2)
    (hf : F*α ≤ g.allowance * κ₁) (hb : 2*(D₀*|t'|) ≤ g.allowance) :
    g.Prices x l ρ (fun j => a.rules j.1) := by
  refine .of_forall fun j => ?_
  have hi := installed (x j) ρ.kernel (a.rules j.1)
  refine ⟨fun i hi' z _ => hi.1 i hi'.le z,?_,?_⟩
  · exact controlled a j.1 hr a₀.positive.le (a.small j.1) hi hk g.allowance_pos.le
      g.allowance_le hf
  intro z y
  have he := payment (h₀ j.1) ht (S j.1) j.1 z y
  exact ⟨(Real.exp_le_exp.mpr (neg_le_neg hb)).trans he.1,he.2.trans (Real.exp_le_exp.mpr hb)⟩

omit [Nonempty B] [MeasurableSingletonClass B] in
theorem complete :
    ∀ᶠ j in l, Regular ((x j).layout.grow ((x j).depth+1)) :=
  .of_forall fun j => (p j).regular σ₀ (h₀ j.1) ht

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
