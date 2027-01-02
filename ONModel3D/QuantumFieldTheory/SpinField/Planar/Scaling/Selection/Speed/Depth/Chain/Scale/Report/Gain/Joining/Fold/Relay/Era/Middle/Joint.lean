module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Signed

/-! Pass from an entire measured arm to the original joint word without touching its integer placement or its inverse Gram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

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
    {m N J j B n n₀ l k d : ℕ} {v : ℤ} {R ρ r : Spacing} {ε α : ℝ}
    {K : Channel (width m) A} {p : Site}
    (a : Segment F d j J l v)
    (h : Relay.Layout.Context K N J B a.n p R ρ F b ε a.entrance)
    (Q : Model (↥(Relay.Layout.domain m J) → A))
    (f : ℕ → Readout A Direction m N J ρ) (g : ℕ → Readout A ℝ m N J ρ)

open Density.Graph
open Survey (Index)

variable {M : Signal.Mark → (↥(Relay.Layout.domain m J) → A) → Direction}
    {X : Direction} {E : ℝ} {U : ℕ → κ → ℕ → ℝ}

local notation "Z" => Density.Graph.Limb.reader Q (Density.Graph.Limb.joint b t (Prod.fst q) a.entrance (a.n-1) j (Endpoint.measured h f) M)
local notation "Y" => ∏ i : Index (marks b t j u), M (List.get (marks b t j u) i)

theorem Segment.joint_read (he : F.ends = b.ends) (hq : q.2.val = F.period^v)
    (hm : 1 ≤ l) (hw : Ready α t j u)
    (hf : ∀ i ∈ u, 4 * (q.2.val/F.ratio.val) < QFTInfra.Foundation.radius ((Density.Graph.Limb.lettersAt b t i).1-q.1))
    (ha : ∀ o ≤ k, |coeff o (C ((F.period^j)^3) * X) -
      ((F.period^v)^3)⁻¹ * recent (arm (h.system Q f g) B (remove Q Y) a.n) U l o| ≤ E) :
    ∀ o ≤ k, |coeff o (C ((F.period^j)^3) * X) -
      ((F.period^v)^3)⁻¹ * recent
        (fun i c w => coeff w (Z (Density.Graph.Limb.original b t u * Density.Graph.Limb.current b F Z q i c))) U l o| ≤ E := by
  intro o ho
  have h₁ := ha o ho
  have hf₀ : ∀ i ∈ u, 4 * (Signal.step F j * Layout.level F.ratio a.entrance (a.n-1)).val <
      QFTInfra.Foundation.radius ((Density.Graph.Limb.lettersAt b t i).1-q.1) := by
    rw [a.smaller hq hm]
    exact hf
  have h₂ := Limb.recent_joint h Q f g he (a.signed hq) (n₀ := a.n-1)
    (by omega) hw hf₀ M a.keep U o
  rw [h.plan.ratio] at h₂
  rwa [← h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
