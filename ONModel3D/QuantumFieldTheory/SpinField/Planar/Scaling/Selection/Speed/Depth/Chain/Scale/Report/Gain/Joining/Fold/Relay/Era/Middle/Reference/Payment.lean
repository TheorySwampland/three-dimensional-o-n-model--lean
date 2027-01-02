module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Passage

/-! Combine the fixed shortening quote with the measured arm estimate. The outside radius and the requested accuracy may be further enlarged after this choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 2600000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 1536

open Filter Meet Network Density.Graph
open Network.Flow (Frame Tuning Wide)
open Network.Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Lag.Puncture
open WordJet (Direction testNorm)
open Density.Graph.Exterior.Measured.Gram (localize)
open Selection.Reference (Expansion)
open Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Real (exp)
open scoped Topology Classical

variable {κ A X : Type} [Fintype κ] [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {N : Tuning κ} {b : Book κ}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w J : ℕ → ℝ} {o : F.Tables} {α : Wide}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {g : Filter ℕ} {drift : Family ℕ X X} {d : ℕ → X}
    {k M M' s j : ℕ} {B C D G : ℝ}

def Payment (w : ℕ → ℝ) (F : Frame κ) (N : Tuning κ) (b : Book κ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (o : F.Tables) (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Family ℕ X (Table.Map F.Tone)) (k M M' s j : ℕ) (B C : ℝ) : Prop :=
  Quoted w mark U o α R p N.apart k M s j (enlarge F N B) ∧
    ∀ ξ, ‖ξ‖ ≤ 1 → ∀ {L : Space Direction →ₗ[Direction] Direction} {t : F.Tone}
      {ε : ℝ} {z : Site} {d₀ : ℕ} {x : Point 2} {u v : ℤ} {i : Fin 2}
      {E₄ : ℝ} {P M₆ : ℕ} {T : Finset Signal.Mark},
    Measure.Applied w b L o α R p s ξ k M₆ t ε j (anchor t j z+x)
      (4*(F.period^v/F.ratio.val)) (E₄*window w s) P →
    M' ≤ M₆ → C ≤ E₄ → L 1 = 1 → 2+2*Reconcile.Endpoint.length F ≤ P →
    Limb.Pinned t mark U s j ξ (anchor t j z+x) (4*(F.period^v/F.ratio.val)) T L →
    ⌊(F.tone u).val/(Signal.step F j).val⌋₊ = d₀ → extra F N j z d₀ i u v ⊆ T →
    ∀ {l : ℕ}, Region t (anchor t j z) x u v l (B*window w s) → ∀ c,
      testNorm k 1 (response b F N (localize L (anchor t j z,F.tone u)) u v x i l c) ≤
        exp (C*window w s)

theorem combine (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3))
    (ha : Flow.Room.Ample F N F.bound) (hw : 1 ≤ window w s)
    (hG : Quoted w mark U o α R p N.apart k M s j (enlarge F N B) ∧
      Refined w mark U o α R p k M s j (enlarge F N B) G)
    (hD : ∀ ξ, ‖ξ‖ ≤ 1 → Baseline F N b w o α R p s ξ k B C D M') :
    Payment w F N b mark U o α R p k M M' s j B (max C (2*G+D)) := by
  refine ⟨hG.1,?_⟩
  intro ξ hξ L t ε z d₀ x u v i E₄ P M₆ T h hM hE hL hP hpin hr hT l hR c
  exact (expense hf hp ha hw hG.2.1 (hD ξ hξ) hξ h hM ((le_max_left ..).trans hE)
    hL hP hpin hr hT hR c).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hw)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
