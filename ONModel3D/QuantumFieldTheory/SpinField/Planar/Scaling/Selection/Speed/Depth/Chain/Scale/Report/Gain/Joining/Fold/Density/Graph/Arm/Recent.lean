module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Mount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Vacuum

/-! The retained measured sum on an original list uses the same
substitution and the same local currents for every complete word.
The observation may depend on the actual old integer site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow TreeJet Critical Reference PowerSeries
open Flow.Mark (Book)
open WordJet (Direction)
open QFTInfra.Foundation (radius)
open Reconcile
open Relay.Layout (Readout)
open Relay.Era (recent)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A : Type} [Fintype κ] [DecidableEq κ] [Fintype A]
    {b : Book κ} {F : Frame κ} {t : F.Tone} {u : Words t} {q : Sphere}
    {m N J j B n n₀ l : ℕ} {R ρ r : Spacing} {ε α : ℝ}
    {K : Channel (width m) A} {p : Site}
    (h : Relay.Layout.Context K N J B n p R ρ F b ε r)
    (Q : Model (↥(Relay.Layout.domain m J) → A))
    (f : ℕ → Readout A Direction m N J ρ) (g : ℕ → Readout A ℝ m N J ρ)

theorem recent_joint (he : F.ends = b.ends)
    (hq : Signal.step F j * Relay.Layout.level F.ratio r n = q.2)
    (hn : n ≤ n₀ + 1) (hw : Ready α t j u)
    (hf : ∀ a ∈ u, 4 * (Signal.step F j * Relay.Layout.level F.ratio r n₀).val <
      radius ((lettersAt b t a).1-q.1))
    (M : Signal.Mark → (↥(Relay.Layout.domain m J) → A) → Direction)
    (hm : l ≤ n) (U : ℕ → κ → ℕ → ℝ) (k : ℕ) :
    let L := reader Q (joint b t q.1 r n₀ j (Endpoint.measured h f) M)
    recent (Relay.Era.arm (h.system Q f g) F.ratio.val
      (Relay.Era.Middle.remove Q (∏ i : Survey.Index (marks b t j u), M ((marks b t j u).get i))) n)
        U l k =
      recent (fun j' c a => coeff a (L (original b t u * current b F L q j' c))) U l k := by
  intro L
  have hv := extend_matching F b q.1 (Signal.step F j) r n₀ (Endpoint.measured h f)
    (M ∘ lattice (Signal.step F j) (origin t))
  have hs := mounted_to h Q f g he hq hv hn
  rw [← original_read b hw (Endpoint.measured h f) M hf]
  exact hs.recent he hm (original b t u) U k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
