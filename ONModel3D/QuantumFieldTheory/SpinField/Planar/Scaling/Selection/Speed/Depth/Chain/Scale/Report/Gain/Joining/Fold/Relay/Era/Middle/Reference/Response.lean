module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Conversion

/-! The actual old reference pair converts to its standard coordinates in the same finite reader. The only multiplier is the square of the measured physical ratio. -/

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

def response (b : Book κ) (F : Frame κ) (N : Tuning κ)
    (L : Space Direction →ₗ[Direction] Direction) (u v : ℤ) (x : Point 2) (i : Fin 2)
    (l : ℕ) (e : κ) :=
  L (pair 0 (F.tone 0) (F.finer N.apart) i *
    Limb.current b F L (localSphere F u v x) l e)

theorem converted (h : Limb.Pinned t mark U s j ξ (y₀+x) δ₀ T L)
    (hh : ∃ a : ℤ, F.ends.unit.val = F.period^a)
    (h₀ : 4*F.period^v ≤ QFTInfra.Foundation.radius x) (h₁ : 4*F.period^v ≤ QFTInfra.Foundation.radius (x-Tile.axis (F.tone u).val))
    (hr : ⌊(F.tone u).val/(Signal.step F j).val⌋₊ = d₀)
    (hT : ends z d₀ d₀ i ⊆ T) (hT' : ends z d₀ d₁ i ⊆ T)
    (hw : constantCoeff (Ratio.weight F mark U s j ξ (phase F u) N.apart) ≠ 0)
    (l : ℕ) (e : κ) :
    L (pair y₀ r₀ r₀ i * Limb.current b F L (y₀+x,F.tone v) l e) =
      P₀^2 * response b F N L₀ u v x i l e := by
  have hb : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  have hn : δ₀ < 4*F.period^v := mul_lt_mul_of_pos_left
    (div_lt_self (zpow_pos F.period_pos v) hb) (by norm_num)
  have hu := original_size hh j u
  have hT₀ : ends z d₀ (Ratio.distance F j (phase F u) 0) i ⊆ T := by
    rwa [← hu,hr]
  refine (Limb.Axis.convert h (hn.trans_le h₀) (hn.trans_le h₁)
    hr hu (size hh j N.apart u) hT₀ hT' hw _).trans ?_
  exact congrArg (P₀^2 * ·) (local_read b F L y₀ x u v (F.finer N.apart) i l e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
