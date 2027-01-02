module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Control

/-! Use the common signed trajectory for the two atoms of a gauge diagram. The chosen list can have either order and both references retain their exact natural floors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

open Meet.Trajectory (layer)
open Network.Flow (Fit)
open Finset
variable {B G : ℝ} {J : ℕ → ℝ}

open Reconcile
open Meet.Weight (threshold actual start)
open Lag.Ordinary (argument)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open Depth (move)
variable [FiniteDimensional ℝ X] {D η μ ε : ℝ} {b : Book κ} {t : F.Tone}
    {V : ℕ → ℕ → List Signal.Mark → X → Direction} {i : ℤ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {L r : ℕ} {δ α c : ℝ} {T : FormalMultilinearSeries ℝ X X}

variable [Fintype κ] [DecidableEq κ]

theorem raw (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z)
    (m : ℕ) (q : Fin 2) (hF : F.period = width r) (hl : (L:ℤ) = (j:ℤ)+i)
    (hx : ‖x‖ ≤ 1) (he : 0 ≤ α+δ)
    (hu : Ready ε (tone hf hp m q) L (atoms _))
    (hc : Substitution.Controls r k 2 mark U V (move i s) L b (tone hf hp m q) ε α δ)
    (hr : Substitution.Common U s j (move i s) L k T) :
    testNorm k 1 (Lag.replace T
      (Short.read b.unit b.base b.left b.right V (move i s) L (tone hf hp m q)) x -
      measured F mark U s j x i m (width r^L) q) ≤ Rebase.price T k * (α+δ) := by
  let t := tone hf hp m q
  let v := Contact.marks b t L (atoms t)
  let S := univ.image fun d : Survey.Index v => (v.get d).1
  have hw : ∀ d : Survey.Index v, (v.get d).1 ∈ S := fun d => mem_image_of_mem _ (mem_univ d)
  have hcode := code b hf hp m q hF hl
  obtain ⟨ha,hb⟩ := hc _ hu (card hf hp m q).le S hw
  rw [plain hf (unmarked hf hp m q),← evaluate F mark U s j x i m _ q hcode]
  exact Substitution.direct_bound hr hx he ha (hb (site_bound hcode) _ (included hcode))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
