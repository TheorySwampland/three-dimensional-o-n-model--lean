module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Fund
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Frozen
import Mathlib.Tactic.Linarith

/-! Only a lower magnetic test is needed for the enlarged initial
window. Its cutoff is chosen before taking the mesh limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Rows Prices PricesAt Profile)
open Layer.Issue (source)
open Layer (Sensor Spot Pixel)
open NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open History (Disclosure)
open Passage.Cover (Canonical)
open Real (exp)
open Frontier.Letter.Physical (indexDecidable stopDecidable loss Tables)
attribute [local instance 2000] indexDecidable stopDecidable
variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m n k ℓ R R₁ v d t₀ r₀ : ℕ} {c χ κ η α δ β H z : ℝ}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)} {ρ : Tier.Route B (Word B m)}
    {s : List (History.Stage (Word B m × U))}
    {b : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {τ : Balance.Track B ρ J b G} {o : Shield.Lattice.Space} {Z : Finset Site}
    {L : Layout m} {σ : Sensor L} {p : PricesAt B m Z} {r : Rows L B}
    {hξ : IsFreeBoundaryState betaChi ξ} {y : Profile ξ ρ κ η k}

open Filter Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open Joining.Experiment (Pixels)
open Joining.Experiment.Reading (InnerLimit)
open Frontier.Letter.Physical (frames shadows)
open Frontier.Letter.Physical.TreeLaw (Rules charts chartPrice topRule areas samples privateRows)
open Frontier.Letter.Physical.Window (region bridge chosen)
open scoped Topology

variable {T₀ : Tilt (Word B m)} {δ' D₀ t' : ℝ} {j N a : ℕ}
    {Q : FieldLaw 2} {U₀ : Reference.Sensor (Field 2) B}
    {g : Menu ξ m s.length η χ c}

open Translation.Placement
open Recovery.Letter.Restart.Symmetry (Group3)
open Joining.Experiment.Reading (Panel groupedReader)
open Frontier.Letter.Physical.Cut (cutoff)
variable {β₀ : Group3 →* Equiv.Perm B} {W : Reader B} {Δ : ℝ}
    {T : ℕ → Tilt (Word B m)} {S : ℕ → ℕ} {d₀ : ℕ × ℕ → ℕ}
    {outer₀ : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone}
    {decoder : Decoder Index B} {σ₀ : SpinConfiguration 2}
    {h₀ : ∀ n, (T n).Disk δ' D₀} {ht : |t'| < δ'}
    {p₀ : ℕ × ℕ → Pixels B} {x₀ : ∀ j, Profile ξ ρ κ η (d₀ j)}
    {K : ℕ → Rules B m} {L₀ : ℕ} {κ₁ : ℝ}
local notation "F₀" => (atTop.curry atTop : Filter (ℕ × ℕ))

set_option maxHeartbeats 1300000 in
theorem collected (hξ : IsFreeBoundaryState betaChi ξ) (τ : Balance.Track B ρ J b G)
    (P : Pair ξ m s.length η χ c)
    (hd : ∀ᶠ n in atTop, Tendsto (fun i => d₀ (n,i)) atTop atTop)
    (hp : Panel ξ L₀ β₀ ρ κ η outer₀ decoder σ₀ h₀ ht d₀ p₀ x₀)
    (hκ : 0 < κ₁) (hu : κ₁ ≤ 1) (hk : ∀ w y, κ₁ ≤ (ρ.kernel w).mass y)
    (hw : Tested (s := s) P.menu ρ outer₀ decoder h₀ ht d₀ p₀) :
    Comparisons (s := s) P (Pixels.samples p₀ σ₀ h₀ ht S d₀) τ (fun j => K j.1) hξ F₀ := by
  intro v hv i
  apply eventually_curry_iff.mpr
  filter_upwards [hp.inner,hp.full,hd,hw i v hv] with n hi hf hh h
  obtain ⟨a,_,hb⟩ := cutoff ((T n).zone ∪ box (S n)).card 0 P.menu.cost
  let j := 2*P.menu.width*a+P.menu.d
  have hr := hi j
  have he : Pixels.rawSites m ((T n).zone ∪ box (S n)) j =
      ((charts (T n) (S n) n).grow (j+1)).leaf :=
    Pixels.leaves (L := charts (T n) (S n) 0) (R := charts (T n) (S n) n) rfl _
  rw [he] at hr
  exact fund (s := s) (T₀ := T n) (fun l => p₀ (n,l)) σ₀ (h₀ n) ht
    (R := S n) (N := n) (fun l => d₀ (n,l)) (K n) hξ τ P.menu hh hr hf
    hκ hu hk hb le_rfl (h a hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end

/-! The initial comparison uses exactly the installed family and its
actual site prices, including the neutral padding sites. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout Rows Prices PricesAt Profile)
open Layer.Issue (source)
open Layer (Sensor Spot Pixel)
open NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open History (Disclosure)
open Passage.Cover (Canonical)
open Real (exp)
open Frontier.Letter.Physical (indexDecidable stopDecidable loss Tables)
attribute [local instance 2000] indexDecidable stopDecidable
variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m n k ℓ R R₁ v d t₀ r₀ : ℕ} {c χ κ η α δ β H z : ℝ}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)} {ρ : Tier.Route B (Word B m)}
    {s : List (History.Stage (Word B m × U))}
    {b : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {τ : Balance.Track B ρ J b G} {o : Shield.Lattice.Space} {Z : Finset Site}
    {L : Layout m} {σ : Sensor L} {p : PricesAt B m Z} {r : Rows L B}
    {hξ : IsFreeBoundaryState betaChi ξ} {y : Profile ξ ρ κ η k}

open Filter Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open Joining.Experiment (Pixels)
open Joining.Experiment.Reading (InnerLimit)
open Frontier.Letter.Physical (frames shadows)
open Frontier.Letter.Physical.TreeLaw (Rules charts chartPrice topRule areas samples privateRows)
open Frontier.Letter.Physical.Window (region bridge chosen)
open scoped Topology

variable {T₀ : Tilt (Word B m)} {δ' D₀ t' : ℝ} {j N a : ℕ}
    {Q : FieldLaw 2} {U₀ : Reference.Sensor (Field 2) B}
    {g : Menu ξ m s.length η χ c}

open Translation.Placement
open Recovery.Letter.Restart.Symmetry (Group3)
open Joining.Experiment.Reading (Panel groupedReader)
open Frontier.Letter.Physical.Cut (cutoff)
variable {β₀ : Group3 →* Equiv.Perm B} {W : Reader B} {Δ : ℝ}
    {T : ℕ → Tilt (Word B m)} {S : ℕ → ℕ} {d₀ : ℕ × ℕ → ℕ}
    {outer₀ : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone}
    {decoder : Decoder Index B} {σ₀ : SpinConfiguration 2}
    {h₀ : ∀ n, (T n).Disk δ' D₀} {ht : |t'| < δ'}
    {p₀ : ℕ × ℕ → Pixels B} {x₀ : ∀ j, Profile ξ ρ κ η (d₀ j)}
    {K : ℕ → Rules B m} {L₀ : ℕ} {κ₁ : ℝ}
local notation "F₀" => (atTop.curry atTop : Filter (ℕ × ℕ))

open Joining.Experiment (Capacity Installed)
open Meet.Terminal (rule)
open Calibration (Adjustment)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M l₀ : ℕ} {K₀ : Channel (width m) B}
    {hc : Meet.Mixing.Interior K₀} {F H₀ α₀ : ℝ} {adj : Adjustment B E m l₀}
    {a₀ : Capacity hc F α₀ H₀} {q : Law B}

set_option maxHeartbeats 1500000 in
theorem charge (hξ : IsFreeBoundaryState betaChi ξ)
    (hd : ∀ᶠ n in atTop, Tendsto (fun i => d₀ (n,i)) atTop atTop)
    (hp : Panel ξ L₀ β₀ ρ κ η outer₀ decoder σ₀ h₀ ht d₀ p₀ x₀)
    (τ : Balance.Track B ρ J b G)
    (P : Pair ξ m s.length η χ c)
    (a : Installed a₀ adj q β₀ M (atTop : Filter ℕ))
    (hr : ρ.kernel = rule hc 0)
    (hκ : 0 < κ₁) (hu : κ₁ ≤ 1) (hk : ∀ w y, κ₁ ≤ (ρ.kernel w).mass y/2)
    (hf : F*α₀ ≤ P.menu.allowance * κ₁) (hb : 2*(D₀*|t'|) ≤ P.menu.allowance)
    (hw : Tested (s := s) P.menu ρ outer₀ decoder h₀ ht d₀ p₀)
    {D : ℝ} (h : Screen (s := s) P hξ τ κ N H D) :
    (Profile.model (u := Pixels.samples p₀ σ₀ h₀ ht S d₀) hξ a.lift.rules x₀).Screen τ F₀ N 0 H D := by
  exact h a.lift.rules x₀ hp.boxes (Menu.complete p₀ σ₀ h₀ ht)
    (Menu.prices p₀ σ₀ h₀ ht P.menu a hr hk hf hb)
    (collected (K := a.rules) hξ τ P hd hp hκ hu (fun w y => by linarith only [hκ,hk w y]) hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
