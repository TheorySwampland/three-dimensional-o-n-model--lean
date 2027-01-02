module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Priced

/-! A change of enclosing chart does not change whether the test is taken before or after the microscopic tilt. Thus the whole hit function is preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue Sensor Spot)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m}
    {o z : Space} {a b : ℝ} {x y : L.Index} {p : Site}

variable {u : MeshScale m} {σ : Sensor L}
    {g : Scene L ℓ N v R o σ} {G : Scene L ℓ M w R z σ}
    {r : Issue L n → Prop} {d k : ℕ}
    {s : Query L n ℓ N v R o} {S : Query L n ℓ M w R z}
open Layer.Spot (reweight probes)
open Recovery.Letter (Word)
open History (Stage)
open Raw (Weight Probe)
open MeasureTheory

variable {B U : Type} [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {μ ν : Weight L.region (L.State B U)} {α δ β : ℝ} {m₀ : ℕ}

omit [Fintype B] [Fintype U] [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
theorem reweight_eq (g : Scene L ℓ N v R o σ)
    (G : Scene L ℓ M w R z σ) (c : Choice R (ranks n R) m₀ α δ β)
    (r : Issue L n → Prop) (k d : ℕ)
    (μ ν : Weight L.region (L.State B U)) (he : s.val = S.val) :
    reweight (Zoom.ledger g c r k d) μ ν s = reweight (Zoom.ledger G c r k d) μ ν S := by
  have hl : L.level (source s.val) ≤ N := s.property.1
  have hr : L.level (source S.val) ≤ M := S.property.1
  rw [he] at hl
  change (if N+1-L.level (source s.val) < N-k then μ else ν) =
    (if M+1-L.level (source S.val) < M-k then μ else ν)
  rw [he]
  split <;> split <;> first | rfl | omega

def probeAt (g : Scene L ℓ N v R o σ)
    (s : List (Stage (Word B m × U))) (b : U → B)
    (c : Choice R (ranks s.length R) m₀ α δ β)
    (r : Issue L s.length → Prop) (k d : ℕ) (μ ν : Weight L.region (L.State B U)) :=
  probes σ b s (g.dossier d r) (reweight (Zoom.ledger g c r k d) μ ν)

theorem probe_eq (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (G : Scene L ℓ M w R z σ) (s : List (Stage (Word B m × U))) (b : U → B)
    (c : Choice R (ranks s.length R) m₀ α δ β)
    (r : Issue L s.length → Prop) (k d : ℕ) (μ ν : Weight L.region (L.State B U))
    {i : Query L s.length ℓ N v R o} {j : Query L s.length ℓ M w R z} (he : i.val = j.val) :
    probeAt g s b c r k d μ ν i = probeAt G s b c r k d μ ν j := by
  unfold probeAt probes
  rw [dossier_eq u g G d r he,reweight_eq g G c r k d μ ν he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
