module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Checks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Supply

/-! Apply the limiting comparison uniformly over the actual admissible
requests, including their retained root walks. -/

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

open Frontier.Letter.Physical.TreeLaw (samples areas privateRows supply common_marginal certificate)

variable (p : ℕ → Pixels B) (σ₀ : SpinConfiguration 2) (h₀ : T₀.Disk δ' D₀)
    (ht : |t'| < δ') (depth : ℕ → ℕ) (K : Rules B m)

local notation "L₀" => charts T₀ R N
local notation "areas₀" => areas p R depth T₀
local notation "sample₀" => samples p σ₀ h₀ ht R N depth

set_option maxHeartbeats 1300000 in
theorem screened (hν : IsFreeBoundaryState betaChi ν) (τ : Balance.Track B ρ J b₀ G)
    (g : Menu ν m s.length δ χ c)
    (hd : Tendsto depth atTop atTop)
    (hp : InnerLimit ν Q sample₀ ρ.kernel U₀ ((L₀).grow (j+1)).leaf j)
    (hf : ∀ x, Tendsto (fun i => (sample₀ i).moment ν ρ.kernel (L₀).leaf x)
      atTop (𝓝 (entries T₀.base (L₀).leaf x)))
    (hκ : 0 < κ) (hu : κ ≤ 1) (hk : ∀ w y, κ ≤ (ρ.kernel w).mass y)
    (ha : 2*g.volume i₀ v ≤ a)
    (hb : (3:ℝ)^(T₀.zone ∪ box R).card ≤ c * exp a)
    (hj : 2*g.width*a+g.d ≤ j)
    (hw : ∀ᶠ l in atTop, g.checks (s := s) ρ.kernel K h₀ ht R N U₀ Q (depth l)
      j a v i₀ z (areas₀ l)) :
    ∀ᶠ l in atTop, g.Screened (s := s) ((region L₀ (areas₀ l)).grow (depth l+1))
      (privateRows p σ₀ h₀ ht R N depth ρ.kernel K l) τ (chartPrice h₀ ht R N) hν
      (depth l) i₀ v z := by
  have hm := common_marginal p σ₀ h₀ ht R N depth K τ hd hp hf
  have hx := supply p σ₀ h₀ ht R N depth K (R₁ := (g.R:ℝ)) (r₀ := g.r₀) (s := s)
    (d := g.d) hν τ hd hp g.cost g.error_pos g.leakage.1.le g.leakage.2 ha hb
  filter_upwards [hw,hx] with l hl hr
  obtain ⟨hi,hh⟩ := hr
  intro ℓ σ y mask hz
  have ht' : depth l ≤ depth l+1+i₀+1 := by omega
  have he : (Zoom.ledger y g.step mask (depth l) g.d).pivot = i₀+2 := by
    change depth l+1+i₀+1-depth l = _
    omega
  exact hh (g.trailRoom y (depth l) mask) (g.trailEpoch y (depth l) mask) hz ht'
    ((Zoom.ledger_order y g.step mask (depth l) g.d).count he.le)
    hj (certificate τ Experiment.Layout.forest_separate ht' hκ hu hk hm (hl y mask hz hi))

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
