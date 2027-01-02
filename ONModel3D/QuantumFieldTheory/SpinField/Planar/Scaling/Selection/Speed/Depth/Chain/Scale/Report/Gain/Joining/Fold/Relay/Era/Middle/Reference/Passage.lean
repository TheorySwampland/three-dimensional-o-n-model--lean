module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Error

/-! Move the whole one-sided axial reference into its standard coordinates. The comparison keeps the complete recent sum and charges the two scalar changes of unit once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Critical Network
open Network.Flow (Frame Sphere Tuning)
open Network.Flow.Mark (Book Space Leg token)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest nearest_add)
open Lag.Puncture
open Density.Graph
open WordJet (Direction)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {t : F.Tone}
    {d r : Spacing} {z : Site} {x : Point 2} {j : ℕ}

open Density.Graph.Exterior.Measured.Gram (localize)
open Selection.Reference (Expansion)
open PowerSeries (coeff constantCoeff)
variable [Fintype κ] [DecidableEq κ]
    {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {s d₀ : ℕ} {ξ : X} {i : Fin 2}
    {T : Finset Signal.Mark} {L : Space Direction →ₗ[Direction] Direction}
    {u v : ℤ} {N : Tuning κ} {b : Book κ}

local notation "r₀" => F.tone u
local notation "y₀" => anchor t j z
local notation "δ₀" => 4*(F.period^v/F.ratio.val)
local notation "d₁" => Ratio.distance F j (phase F u) N.apart
local notation "L₀" => localize L (y₀,r₀)
local notation "P₀" => Ratio.physical F mark U s j ξ (phase F u) N.apart

open WordJet (testNorm)
variable {k m : ℕ} {A₀ B D δ E : ℝ} {V : ℕ → κ → ℕ → ℝ} {Y Z : Direction}

theorem passage (h : Limb.Pinned t mark U s j ξ (y₀+x) δ₀ T L)
    (hh : ∃ a : ℤ, F.ends.unit.val = F.period^a)
    (h₀ : 4*F.period^v ≤ QFTInfra.Foundation.radius x) (h₁ : 4*F.period^v ≤ QFTInfra.Foundation.radius (x-Tile.axis (F.tone u).val))
    (hr : ⌊(F.tone u).val/(Signal.step F j).val⌋₊ = d₀)
    (hT : ends z d₀ d₀ i ⊆ T) (hT' : ends z d₀ d₁ i ⊆ T)
    (hu : constantCoeff (Ratio.weight F mark U s j ξ (phase F u) N.apart) ≠ 0)
    (hp : Paid k 1 A₀ δ Z P₀) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ht : ∀ l < m, ∀ c, testNorm k 1 (response b F N L₀ u v x i l c) ≤ B)
    (hv : ∀ l < m, ∀ c q, q ≤ k → |V (l+1) c q| ≤ D)
    (hy : ∀ q ≤ k, |coeff q Y - ((F.period^v)^3)⁻¹ * recent
      (fun l c h => coeff h
        (L (pair y₀ r₀ r₀ i * Limb.current b F L (y₀+x,F.tone v) l c))) V m q| ≤ E) :
    ∀ q ≤ k, |coeff q Y - ((F.period^v)^3)⁻¹ * recent
      (fun l c h => coeff h (Z^2 * response b F N L₀ u v x i l c)) V m q| ≤
        E + cost κ k m (F.period^v) A₀ B D δ := by
  refine change hp hB hD ht hv ?_
  simpa only [converted (b := b) h hh h₀ h₁ hr hT hT' hu] using hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
