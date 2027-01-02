module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Pinned

/-! Keeping both reference marks in the finite observation makes the exterior product exactly the original two spins at their designated common unit. -/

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

open Selection.Reference (Expansion Channel)
open TreeJet (Baseline)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open PowerSeries (C constantCoeff)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s n d₀ d₁ : ℕ} {K : Channel (width m) A}
    {U : ℤ → Expansion ℕ A X} {mark : Fin 2 → A → ℝ}
    {hb : Baseline U s (-(j:ℤ))} {S : Finset Site} {i : Fin 2}
    {c : Site} {T : Finset Signal.Mark} {a u : Spacing} {b : Book κ}

def ends (z : Site) (d₀ d₁ : ℕ) (i : Fin 2) : Finset Signal.Mark :=
  {(z,d₁,i),(z + Survey.axis d₀,d₁,i)}

theorem ends_card (z : Site) (d₀ d₁ : ℕ) (i : Fin 2) :
    (ends z d₀ d₁ i).card ≤ 2 := by
  unfold ends
  exact (Finset.card_insert_le ..).trans (by rw [Finset.card_singleton])

variable [Fintype κ]
local notation "δ" => 4 * Subtype.val (Signal.step F j * Layout.level F.ratio a n)

theorem pinned (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (ξ : X) (c : Site)
    (Z : ℕ → Point 2 → Fin 2 → (↥S → A) → Direction)
    (h₀ : δ < radius x) (h₁ : δ < radius (x - Tile.axis r.val))
    (hr : ⌊r.val/(Signal.step F j).val⌋₊ = d₀)
    (hu : ⌊u.val/(Signal.step F j).val⌋₊ = d₁)
    (hT : ends z d₀ d₁ i ⊆ T) (hz : z ∈ S) (hp : z+Survey.axis d₀ ∈ S) :
    Limb.place (Limb.joint b t (anchor t j z + x) a n j Z
      (Measure.pinned K g mark hb S ξ c T)) (pair (anchor t j z) r u i) =
      Oriented.product mark U s j ξ (z,d₁,i) (z+Survey.axis d₀) hz hp := by
  have ha : (z,d₁,i) ∈ T := hT (by simp [ends])
  have hb' : (z+Survey.axis d₀,d₁,i) ∈ T := hT (by simp [ends])
  rw [pair_read Z _ u i h₀ h₁,hr,hu,
    Measure.pinned_of_mem K g mark hb S ξ c ha hz,
    Measure.pinned_of_mem K g mark hb S ξ c hb' hp,mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
