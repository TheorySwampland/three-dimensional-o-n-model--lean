module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Supported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Applied
import Mathlib.Tactic.Linarith

/-! The measured table tests hold on every fixed physical window before restriction to a particular observation. Use the restart rows produced by the installed rules. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (Sample Profile Layout Rows PricesAt)
open Shield.Layer (Issue Sensor)
open History (Stage Disclosure)
open Passage.Cover (Canonical)
open Frontier.Letter.Physical (indexDecidable stopDecidable)
open Frontier.Letter.Physical.TreeLaw (Rules)
open scoped Classical Topology

attribute [local instance 2000] indexDecidable stopDecidable

variable {m n ℓ N R i j k v h : ℕ} {L : Layout m} {z : Site}
    {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ δ χ c : ℝ} {b₀ : U → B} {J : Word B m → Law U} {G : Balance.Book (Word B m) U}
    {s : List (Stage (Word B m × U))} {τ : Balance.Track B ρ J b₀ G}
    {hν : IsFreeBoundaryState betaChi ν} {g : Menu ν m s.length δ χ c}

namespace Menu

open Frontier.Letter.Physical.TreeLaw (charts areas)
open Frontier.Letter.Physical.Cut (cutoff)
open Critical
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open Translation.Placement (Outer Decoder Index)
open Recovery.Letter.Restart.Symmetry (Group3)
open Experiment (Pixels)
open Experiment.Reading (Panel groupedReader)

variable {Q : FieldLaw 2} {β : Group3 →* Equiv.Perm B} {W : Reader B} {Δ δ' D₀ t' : ℝ}
    {T : ℕ → Tilt (Word B m)} {S : ℕ → ℕ} {d₀ : ℕ × ℕ → ℕ}
    {outer₀ : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone}
    {decoder : Decoder Index B} {σ₀ : SpinConfiguration 2}
    {h₀ : ∀ n, (T n).Disk δ' D₀} {ht : |t'| < δ'}
    {p : ℕ × ℕ → Pixels B} {x₀ : ∀ j, Profile ν ρ κ δ (d₀ j)}
    {K : ℕ → Rules B m} {L₀ : ℕ} {κ₁ : ℝ}

local notation "F₀" => (atTop.curry atTop : Filter (ℕ × ℕ))

set_option maxHeartbeats 1800000 in
theorem windows (hν : IsFreeBoundaryState betaChi ν) (τ : Balance.Track B ρ J b₀ G)
    (g : Menu ν m s.length δ χ c)
    (hd : ∀ᶠ n in atTop, Tendsto (fun i => d₀ (n,i)) atTop atTop)
    (hp : Panel ν L₀ β ρ κ δ outer₀ decoder σ₀ h₀ ht d₀ p x₀)
    (hκ : 0 < κ₁) (hu : κ₁ ≤ 1) (hk : ∀ w y, κ₁ ≤ (ρ.kernel w).mass y)
    (hw : g.Tested (s := s) ρ K outer₀ decoder h₀ ht d₀ p) :
    g.Windows (s := s) (Pixels.samples p σ₀ h₀ ht S d₀) F₀ hν τ (fun j => K j.1) := by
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
  exact screened (s := s) (T₀ := T n) (fun l => p (n,l)) σ₀ (h₀ n) ht
    (R := S n) (N := n) (fun l => d₀ (n,l)) (K n) hν τ g hh hr hf
    hκ hu hk ha hb le_rfl (h a ha hb)

open Experiment (Capacity Installed)
open Meet.Terminal (rule)
open Calibration (Adjustment)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M l₀ : ℕ} {K₀ : Channel (Stress.Fixed.Construction.Mesh.Root.Block.width m) B}
    {hc : Meet.Mixing.Interior K₀} {F H α : ℝ} {adj : Adjustment B E m l₀}
    {a₀ : Capacity hc F α H} {q : Law B}

set_option maxHeartbeats 1800000 in
theorem panel_available (hν : IsFreeBoundaryState betaChi ν)
    (hd : ∀ᶠ n in atTop, Tendsto (fun i => d₀ (n,i)) atTop atTop)
    (hp : Panel ν L₀ β ρ κ δ outer₀ decoder σ₀ h₀ ht d₀ p x₀)
    (τ : Balance.Track B ρ J b₀ G)
    (g : Menu ν m s.length δ χ c)
    (a : Installed a₀ adj q β M (atTop : Filter ℕ))
    (hr : ρ.kernel = rule hc 0)
    (hκ : 0 < κ₁) (hu : κ₁ ≤ 1) (hk : ∀ w y, κ₁ ≤ (ρ.kernel w).mass y/2)
    (hf : F*α ≤ g.allowance * κ₁) (hb : 2*(D₀*|t'|) ≤ g.allowance)
    (hw : g.Tested (s := s) ρ a.rules outer₀ decoder h₀ ht d₀ p) :
    g.Available (s := s) (Pixels.samples p σ₀ h₀ ht S d₀) x₀ F₀ hν τ a.lift.rules :=
  available (windows hν τ g hd hp hκ hu (fun w y => by linarith only [hκ,hk w y]) hw)
    hp.boxes (complete p σ₀ h₀ ht) (prices p σ₀ h₀ ht g a hr hk hf hb)

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
