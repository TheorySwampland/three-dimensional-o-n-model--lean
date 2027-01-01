module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Limit.Transfer

/-! A common cell for the fine-grid and local responses, with a convergent sequence of actions. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step Active Mode)
open Placement (Layout)
open Local (letter multiply)
open Initial.Step (stage level mask)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3 Signed bits)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Letter.Packet.Field.Symmetry (Compatible)

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u v b γ Δ σ : ℝ} {n m : ℕ} {η : Wide}
    {P : Probes n F u} {Q : Probes n F v} {R : Family → Jet ℂ n}
    (S : Report.Step F u Δ σ m A Θ) (H : Report.Region S.grading u v S.r b)
local notation "E" => (A → Mass F u)

variable [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    (K : Reference.Channel (width m) A) (ρ : Group3 →* Equiv.Perm A)
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (o : F.Tables) (y : (ι → ℝ) → Table.Map F.Tone)


open Iterate (along run series fiber)
open Local.Level (raw)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary (Stable)

variable {S K ρ hn ψ o y}
    {U : Table.Map F.Tone → A → Mass F u} {Y V : A → Mass F u}

local notation "Q₀" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "π₀" => Initial.Orbit.project (F := F) (u := u) ρ
local notation "G" => along (S.action π₀) y
local notation "T₀" => run G V

namespace Control

variable (C : Control S K ρ hn ψ o y)
    (hu : S.Branch (Initial.Orbit.project ρ) Y U)
    (hs : Stable S (Initial.Orbit.project ρ) Y V U)
    (hv : normalized ρ S.η V)


    [Nonempty A] {I : Type}
    (hz : ∀ i, constantCoeff (Z i) = 0)
    (T : Values n (Mass F u)) (W : Values n (A → Mass F u))
    (p : I → Values n (A → Mass F u) →L[ℝ] ℝ) (g : I → ℝ)
    (hp : ∀ i (v : Values n (A → Mass F u)), v ∈ letterKernel (exteriorRead hn ψ S.protect S.region.small S.η o y) → p i v = 0)

def cell (C : Control S K ρ hn ψ o y) (hu : S.Branch π₀ Y U)
    (hs : Stable S π₀ Y V U)
    (hz : ∀ i, constantCoeff (Z i) = 0)
    (T : Values n (Mass F u)) (W : Values n E)
    (p : I → Values n E →L[ℝ] ℝ) (g : I → ℝ)
    (hp : ∀ i (v : Values n E), v ∈ letterKernel Q₀ → p i v = 0) : Cell (Values n E) I where
  kernel := letterKernel Q₀
  direct := derivative S K hn ψ (U ∘ y)
  compressed := compressed S ρ hn ψ y (U ∘ y)
  project := Center.projection ρ
  background := Center.background T
  outer := W
  probe := p
  gap := g
  null_direct _ h := derivative_mem S K hn ψ (C.branch_analytic hu)
    (C.chartAt S.region.small) C.invariant h
  null_compressed := C.compressed_mem (C.branch_analytic hu) (C.branch_normalized hu)
  null_probe := hp
  decay := C.decay hu hs hz
  replace := C.compare_derivative (C.branch_analytic hu) (C.branch_normalized hu)

include hv in
theorem approach {B : ℕ → Values n E} (hb : Tendsto B atTop (𝓝 W)) :
    Local.Limit.Approach (C.cell hu hs hz T W p g hp)
      (fun j => derivative S K hn ψ (T₀ j)) (fun j => compressed S ρ hn ψ y (T₀ j)) B where
  direct := C.direct_limit hu hs
  compressed := C.compressed_limit hu hs
  outer := hb
  null_direct j _ h := derivative_mem S K hn ψ (C.orbit_analytic V j)
    (C.chartAt S.region.small) C.invariant h
  null_compressed j := C.compressed_mem (C.orbit_analytic V j)
    (.of_forall (orbit_normalized (y := y) hv j))
  replace j := C.compare_derivative (C.orbit_analytic V j)
    (.of_forall (orbit_normalized (y := y) hv j))
  closed := letterKernel_closed _

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
