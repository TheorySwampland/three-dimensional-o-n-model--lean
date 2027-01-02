module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Growth
import Mathlib.Tactic.Ring

/-! Pay for the two equal physical calibration factors and the measured color at the finer scale. The charge keeps the arm length arbitrary within the given window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 1500000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Critical Network Density.Graph
open Network.Flow (Frame Sphere Tuning Wide)
open Network.Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Lag.Puncture
open WordJet (Direction testNorm)
open Density.Graph.Exterior.Measured.Gram (localize)
open Selection.Reference (Expansion)
open PowerSeries (constantCoeff)
open Real (exp)
open scoped Topology Classical

variable {κ : Type} [Fintype κ]
    {F : Frame κ} {t : F.Tone} {N : Tuning κ} {b : Book κ}
    {z : Site} {x : Point 2} {j : ℕ}
    {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {s d₀ k l : ℕ} {ξ : X} {i : Fin 2}
    {T : Finset Signal.Mark} {L : Space Direction →ₗ[Direction] Direction}
    {u v : ℤ}

local notation "y₀" => anchor t j z
local notation "δ₀" => 4*(F.period^v/F.ratio.val)
local notation "d₁" => Ratio.distance F j (phase F u) N.apart
local notation "a₀" => phase F (u-N.apart)
local notation "L₀" => localize L (y₀,F.tone u)
local notation "g₀" => localSphere F u v x
local notation "D₀" => Limb.Axis.diagram F N u v i

open Meet
variable {B C D G W : ℝ}

theorem payment {P Y : Direction}
    (hp : testNorm k 1 P ≤ exp (G*W)) (hy : testNorm k 1 Y ≤ exp (D*W)) :
    testNorm k 1 (P^2*Y) ≤ exp ((2*G+D)*W) := by
  rw [pow_two,add_mul,mul_assoc (2:ℝ) G,two_mul,Real.exp_add,Real.exp_add]
  exact (map_mul_le_mul ..).trans (mul_le_mul
    ((map_mul_le_mul ..).trans (mul_le_mul hp hp (apply_nonneg ..) (Real.exp_pos _).le))
    hy (apply_nonneg ..) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))

open Selection.Path.Series Meet.Resolvent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℕ → ℝ} {o : F.Tables} {α : Wide}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)} {P M' M₆ : ℕ} {ε E₄ : ℝ}

theorem expense (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3))
    (ha : Flow.Room.Ample F N F.bound)
    (hw : 1 ≤ window w s)
    (hG : Priced F mark U k s j (window w s) (enlarge F N B) G)
    (hD : Baseline F N b w o α R p s ξ k B C D M') (hξ : ‖ξ‖ ≤ 1)
    (h : Measure.Applied w b L o α R p s ξ k M₆ t ε j (y₀+x) δ₀ (E₄*window w s) P)
    (hM : M' ≤ M₆) (hE : C ≤ E₄) (hL : L 1 = 1)
    (hP : 2+2*Reconcile.Endpoint.length F ≤ P)
    (hpin : Limb.Pinned t mark U s j ξ (y₀+x) δ₀ T L)
    (hr : ⌊(F.tone u).val/(Signal.step F j).val⌋₊ = d₀)
    (hT : extra F N j z d₀ i u v ⊆ T)
    (hR : Region t y₀ x u v l (B*window w s)) (c : κ) :
    testNorm k 1 (response b F N L₀ u v x i l c) ≤ exp ((2*G+D)*window w s) := by
  obtain ⟨_,hu,hv⟩ := phases F N hw hR.first hR.next
  obtain ⟨h₀,h₁⟩ := hG _ hu _ hv ξ hξ
  rw [corrected hpin hp.lattice hf hp ha hR.left hR.right hr hT h₀]
  exact payment h₁ (hD h hM hE hL hP hR i c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
