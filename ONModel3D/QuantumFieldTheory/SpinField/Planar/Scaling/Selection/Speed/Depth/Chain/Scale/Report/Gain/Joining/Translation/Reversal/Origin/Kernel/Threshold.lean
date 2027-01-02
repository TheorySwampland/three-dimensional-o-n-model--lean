module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel.Orbit

/-! Along a real stationary curve, the channel discrepancy extends to an analytic family annihilated by all exterior measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel

open Network Network.Flow Finset Filter
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing complexSeries)
open Slot (Mass)
open Scaling.Selection.Letter.Period
open Scaling.Selection.Letter.Period.Magnetic
open Scaling.Selection.Letter.Period.Magnetic.Recovery
open Scaling.Selection.Letter.Period.Magnetic.Germ (formal specialize)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Planar.Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Frame κ} {u Δ σ : ℝ} {n m d M : ℕ}
    {S : Report.Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A} {o : F.Tables}
    {D : Fin d → MvPowerSeries (Fin d) ℝ}
    {ξ : (Fin d → ℝ) → Table.Map F.Tone} {γ : ℝ → Fin d → ℝ}
    {Y : A → Mass F u} {B : Table.Map F.Tone → A → Mass F u}
    {O : Flow.Family} (hO : Exterior F u O)
    (hb : S.Branch (Initial.Orbit.project ρ) Y B)

local notation "U" => B ∘ ξ
local notation "Ψ" => Slot.pairing S.protect S.region.small S.η O o

set_option maxHeartbeats 1300000

variable {τ : Type} [Fintype τ] {g : τ → (Fin d → ℝ) → ℝ}
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin d) (D i)) g)
    (hg : ∀ j, AnalyticAt ℝ (g j) 0) (hz : ∀ i, MvPowerSeries.constantCoeff (D i) = 0)
    (hC : ∀ M n : ℕ, ∀ hn : n ≤ M, ∀ ψ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet n,
      Full.Step.Control S K ρ hn ψ o ξ)

open Slot (scale)
open Acceleration.Support (Space toSlot)
open Precision.Chart

variable (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (hs : ∀ᶠ t in 𝓝 0, (fun j => g j (γ t)) = 0)
    (ℓ : ℕ) (hk : Meet.Mixing.Interior K)
    (hv : (scale F ℓ).val/2 < 1/2)
    (hI : ∀ᶠ t in 𝓝 0, Initial.Place.Invariant F
      (Flow.value F.cost F.period_pos (F.put o S.η.width (ξ (γ t))) S.η.width))

local notation "r" => Subtype.val (scale F ℓ)
local notation "Z₀" => fun t => B (ξ (γ t))

include hb hi hg hz hC hγ h₀ hs hI in
theorem difference_null (c : A) :
    ∃ f : ℝ → Space F (r/2) r {0}, AnalyticAt ℝ f 0 ∧
      f 0 = difference ℓ S hk (B S.op.base) c ∧
      ∀ᶠ t in 𝓝 0, ∀ W, Exterior F (r/2) W →
        Slot.pairing S.protect hv S.η W o (ξ (γ t)) (toSlot r (f t)) = 0 := by
  let ψ₀ : QuotientRing (Fin d) D 0 →ₐ[ℝ] RealJet 0 :=
    (Algebra.ofId ℝ (RealJet 0)).comp
      (UniqueCFT.Rigidity.Arc.QuotientRing.residue D 0 hz)
  have C := hC 0 0 le_rfl ψ₀
  have hZ := (C.branch_analytic hb).comp_of_eq hγ h₀
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := by simpa only [h₀] using hγ.continuousAt.tendsto
  refine ⟨fun t => difference ℓ S hk (Z₀ t) c,difference_analytic ℓ S hk hZ c,?_,?_⟩
  · change difference ℓ S hk (B (ξ (γ 0))) c = _
    rw [h₀,C.base]
  filter_upwards [hI,hs,ht.eventually (C.branch_normalized hb),
    ht.eventually (stationary_eq hb hi hg hz hC)] with t hi' hs' hn he W hW
  exact difference_slot ℓ S hk (Z₀ t) hv hW C.realizes hn.1 hi' c
    (he hs' _ (Child.back_exterior ℓ S.region.small hW) c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel
end
