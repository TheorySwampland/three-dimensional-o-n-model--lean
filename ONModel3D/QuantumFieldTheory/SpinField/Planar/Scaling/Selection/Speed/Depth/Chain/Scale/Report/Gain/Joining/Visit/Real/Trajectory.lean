module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Advance

/-! The actual initial draw and every one of its projected iterates describe the same finite probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Slot (Mass)
open Report (Step Active Mode)
open Recovery.Local (letter multiply)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3)
open Magnetic.Germ (specialize formal)

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u Δ σ : ℝ} {n m : ℕ}
    {S : Report.Step F u Δ σ m A Θ}
local notation "E" => (A → Mass F u)

variable [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {K : Reference.Channel (width m) A} {ρ : Group3 →* Equiv.Perm A}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {τ : Type} [Fintype τ] {g : τ → (ι → ℝ) → ℝ}

local notation "Π₀" => Initial.Orbit.project (F := F) (u := u) ρ
local notation "obs" => Cylinder.observation S.protect

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Reference (entries Letters Reader Tilt Translation line)
open Letter.Period.Magnetic.Cylinder (cylinder)

variable {hp : 0 < u} [MeasurableSpace A] [MeasurableSingletonClass A]
    {x : Table.Map F.Tone} {V W : A → Mass F u}

local notation "panel" => cylinder S.protect hp S.region.small S.η o x

theorem Advances.iterate (h : Advances S K ρ hp o x) (hv : normalized ρ S.η V)
    {q : Letters A} (hq : entries q = panel V) (k : ℕ) :
    normalized ρ S.η ((S.action Π₀ x)^[k] V) ∧
      entries (K.push^[k] q) = panel ((S.action Π₀ x)^[k] V) := by
  induction k with
  | zero => exact ⟨hv,hq⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨normalized_action S ρ _ _,h _ ih.1 _ ih.2⟩

variable {Ω : ℕ → Type} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)] {T : ∀ n, Tilt (Ω n)}
    {U : Reader A} {μ : FieldLaw 2} {p : Seminorm ℝ (SpinTest 2)} {L : SpinTest 2 → ℝ}

theorem Advances.finite (h : Advances S K ρ hp o x) (hv : normalized ρ S.η V)
    (hT : Tilt.Calibration T p L) (ht : Translation (line L))
    (hg : Reference.Generates (line L) μ) (hr : Meet.Restart.Regular U)
    (h₀ : U.initial μ = panel V)
    (hW : Tendsto (fun k => (S.action Π₀ x)^[k] V) atTop (𝓝 W)) :
    Letter.Stationary.FiniteAt K U L (panel W) := by
  have he : entries (U.sensor.draw μ) = panel V := (U.depth μ K 0).trans h₀
  refine Cylinder.finite S.protect hp S.region.small S.η o hT ht hg hr hW x 0 h₀ ?_
  intro k
  rw [← (h.iterate hv he k).2,← K.entries_advance,← (h.iterate hv he (k+1)).2,
    Function.iterate_succ_apply']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
