module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Chance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Cylinder

/-! The projected table agrees with the genuine channel update whenever the incoming cylinder is a probability law. -/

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
open Letter.Stationary (Generates)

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

open Reference (entries Letters)
open Letter.Period.Magnetic.Cylinder (cylinder)

variable (hp : 0 < u) [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

def Advances (S : Report.Step F u Δ σ m A Θ)
    (K : Reference.Channel (width m) A) (ρ : Group3 →* Equiv.Perm A)
    (hp : 0 < u) (o : F.Tables) (x : Table.Map F.Tone) : Prop :=
  ∀ (V : A → Mass F u), normalized ρ S.η V →
    ∀ q : Letters A, entries q = cylinder S.protect hp S.region.small S.η o x V →
      entries (K.push q) = cylinder S.protect hp S.region.small S.η o x
        (S.action (Initial.Orbit.project ρ) x V)

theorem advances
    (hi : Generates (fun i => complexSeries ι (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : ∀ i, constantCoeff (Z i) = 0)
    (hy : AnalyticAt ℝ y 0) (hb : y 0 = S.op.base)
    (h : ∀ M n : ℕ, ∀ hn : n ≤ M, ∀ ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n,
      Control S K ρ hn ψ o y)
    (hr : S.weights.Realizes K S.mark S.r) :
    ∀ᶠ z in 𝓝 0, (fun j => g j z) = 0 → Advances S K ρ hp o (y z) := by
  filter_upwards [projected hp hi hg hz hy hb h,full_entries hp hi hg hz hy h]
    with z ha hf h₀ V hv q hq
  funext D a
  have he := Seed.push_chance hr q ⟨D,a⟩
  rw [hq] at he
  exact he.trans (((hf h₀ V ⟨D,a⟩).symm).trans (ha h₀ V hv ⟨D,a⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
