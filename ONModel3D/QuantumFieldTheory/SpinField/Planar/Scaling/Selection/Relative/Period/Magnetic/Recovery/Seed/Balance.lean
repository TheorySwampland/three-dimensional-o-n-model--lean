module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Probes

/-! The complete physical parent satisfies all three fine-cell conditions once the balanced digit sums have their prescribed limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Placement (Layout)
open Recovery.Local (letter multiply)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
  (Group3 Signed)
open Full (layout probability derivative)
open Full.Step (Control localJet grid)
open Critical (Spacing)
open Magnetic.Germ (specialize formal)

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u q b γ Δ σ : ℝ} {n m : ℕ}
    {S : Report.Step F u Δ σ m A Θ} (H : Report.Region S.grading u q S.r b)
    [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {K : Reference.Channel (width m) A} {ρ : Group3 →* Equiv.Perm A}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {U : Table.Map F.Tone → A → Mass F u} {Y V : A → Mass F u}
    (C : Full.Step.Control S K ρ hn ψ o y) (hb : S.Branch (Initial.Orbit.project ρ) Y U)

variable [Nonempty A] {v s : ℝ} {a : Spacing} (h₁ : 1 < b)
    (h : Room F q S.η γ) (ha : Aperture F q v u s (width m) a)
    (hp : ∀ i, s ≤ ((layout S).scale i).val) (hs₀ : s ≤ 1)
    {p t : ℕ} {D : Finset Site} {G : (↥D → A) → Jet ℂ n}
    {X : Values n (Mass F q)}

local notation "P₀" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "Q₀" => exteriorRead hn ψ S.protect h.upper S.η o y
local notation "W₁" => localJet S H ρ hn ψ y (U ∘ y)
local notation "W₂" => expand hn ψ (U ∘ y)
local notation "χ" => Local.openTest hn ψ S.protect S.region.small S.η o y
local notation "obs" => Cylinder.observation S.protect ha.margin.positive_outer S.region.small S.η o U
local notation "read₀" => fun c => specialize ψ (formal (obs c ∘ y))

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable (hc : Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Stable
    S (Initial.Orbit.project ρ) Y V U)
    (hz : ∀ i, constantCoeff (Z i) = 0)

include h₁ in
theorem measured_fine (he : Samples W₁ D G h p t a (width m) P₀ X)
    (hm : 1 < (width m:ℝ)) (hr : F.ratio.val^p = (width m:ℝ)) (ht : a.val = pitch m t)
    (hf : Flight K S.r G (read₀))
    (hg : ∀ (g : Signed (Fin 2)) z, G ((ρ (1,g)).symm ∘ z) = G z)
    (w : Letter.Pattern A) (L : Module.Dual ℝ (Jet ℂ n))
    {c : ℝ} (z : Site → ℝ) (hs : HasSum z c)
    (hd : ∀ i, Tendsto (fun d => L (digits K (read₀) G w i d)) atTop (𝓝 (z i))) :
    Fine (C.measured H hb hc hz ha.margin X hp hs₀ w L)
      (harvest K S.r v h W₁ G u) c := by
  have ht₀ := prepared F hr hm ha.margin.positive ht D
  exact ⟨active_total H C hb h₁ h ha he ht₀ hg,
    active_return H C hb h₁ h ha hp he ht₀,
    z,hs,fun i => active_limit H C hb h₁ h ha hs₀ he ht₀ hf w L i (hd i)⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
