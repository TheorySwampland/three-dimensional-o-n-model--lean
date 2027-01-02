module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Duration.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram

/-! At zero clock shift both panel estimates have the same intermediate value. Their sum directly controls the physical reader before gate evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure


open Network Reference WordJet
open Network.Flow (Frame)
open Network.Flow.Mark (Book Space)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open QFTInfra.Foundation (Point)
open Real (exp)
open scoped Classical

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {b : Book κ} {t : F.Tone} {U : ℤ → Expansion ℕ A X}
    {s j k P : ℕ} {x : X} {V : ℕ → ℕ → List Signal.Mark → X → Direction}
    {ε a δ : ℝ} {L : Space Direction →ₗ[Direction] Direction}
    {O : Multiset Flow.Mark.Leg → Prop}

theorem unshifted (b : Book κ) (t : F.Tone) (u : Words t) :
    (Align.relabel b t 0 u).map (Limb.shift 0) = u.map (Limb.lettersAt b t) := by
  rw [Align.relabel,Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  let p := Limb.lettersAt b t i
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
  · change (0 : Point 2) + F.period^(0:ℤ) • p.1 = p.1
    rw [zpow_zero,one_smul,zero_add]
  change F.period^(0:ℤ) * p.2.1.val = p.2.1.val
  rw [zpow_zero,one_mul]

set_option maxHeartbeats 1200000 in
theorem Witness.physical
    (h : Witness U V b ε t s j 0 (Reconcile.Duration.offset j 0) k x 0 L O P δ)
    (hx : ‖x‖ ≤ 1) (hδ : 2*exp (-δ*j) ≤ a) :
    ∀ v : Words t, Ready ε t j v → Mixed O P (v.map (Limb.lettersAt b t)) →
      testNorm k 1 (Contact.probe b V s j t x v - Reconcile.Dynamic.physical b L t v) ≤ a := by
  rw [show Reconcile.Duration.offset j 0 = j by simp [Reconcile.Duration.offset]] at h
  intro v hv hm
  have hp := h v hv
  dsimp only at hp
  rw [unshifted,show Depth.move 0 s = s by simp [Depth.move]] at hp
  obtain ⟨T,h₀,h₁⟩ := hp hm
  rw [Multiset.map_map] at h₁
  rw [two_mul] at hδ
  exact (WordJet.Refine.triangle ..).trans ((add_le_add (h₀ x hx) h₁).trans hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
