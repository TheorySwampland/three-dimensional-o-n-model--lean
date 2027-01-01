module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Fit

/-! A normal test of the whole input graph factors through the actual polynomial column even when its indexing changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Slot (Room scale)
open Acceleration.Menu (graph fold_apply wordGraph Fits location)
open Experiment.Price (shape pins Moves ClearAt)
open Letter.Period.Magnetic.Placement (Layout)
open Recovery.Letter.Restart.Symmetry (point_linear point_linear_apply)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {γ : ℝ} {h : Room F u η γ} {m j n : ℕ} {p q : Flow.Pattern}
    {L : Mass F u →L[ℝ] ℝ} (ht : Tested L) (hp : Calibration.Gap.Fan.Permutes η L)
    (V : Fin 2 → Mass F u)

def mixedCost (V : Fin 2 → Mass F u) (h : Room F u η γ) (r : ℝ) (m j n : ℕ)
    (L : Mass F u →L[ℝ] ℝ) (x : Multiset Mark.Leg) : ℝ :=
  if hv : ∃ p : Flow.Pattern, Fits F u r m j n p ∧ shape F p = x then
    L (wordGraph h hv.choose r m j n V)
  else 0

def mixed (V : Fin 2 → Mass F u) (h : Room F u η γ) (r : ℝ) (m j n : ℕ)
    (L : Mass F u →L[ℝ] ℝ) : Mark.Space ℝ →ₗ[ℝ] ℝ :=
  functional (mixedCost V h r m j n L)

include ht hp

theorem mixed_word (hf : Fits F u r m j n p) :
    mixed V h r m j n L (Mark.word ℝ (p.at F.ends.unit Frame.unit)) =
      L (wordGraph h p r m j n V) := by
  have hh : Mark.word ℝ (p.at F.ends.unit Frame.unit) =
      ∏ i, Mark.token ℝ (pins F p i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    change Mark.token ℝ ((0 : QFTInfra.Foundation.Point 2)+(1:ℝ) • p.point i,
      F.ends.unit*Frame.unit.2,p.color i) = _
    rw [one_smul,zero_add]
    rfl
  rw [hh,mixed,functional_finset]
  have hv : ∃ q : Flow.Pattern, Fits F u r m j n q ∧ shape F q = shape F p :=
    ⟨p,hf,rfl⟩
  change mixedCost V h r m j n L (shape F p) = _
  rw [mixedCost,dite_eq_left hv]
  exact shape_word (h := h) V hv.choose_spec.1 hf hv.choose_spec.2 L ht hp

theorem mixed_column [Fintype κ] (hf : ∀ i, Fits F u r m j n (F.ends.inner i)) (a : κ → ℝ) :
    mixed V h r m j n L (Mark.fill (Mark.column F ℝ) a) =
      L (graph h r m j n V a) := by
  simp only [Mark.fill_apply,Mark.column,Frame.lowWord,map_sum,map_smul,
    Algebra.algebraMap_self,RingHom.id_apply,Acceleration.Menu.graph,fold_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (Finset.sum_congr rfl fun z _ =>
    congrArg (_ • ·) (mixed_word (h := h) ht hp V (hf z)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
