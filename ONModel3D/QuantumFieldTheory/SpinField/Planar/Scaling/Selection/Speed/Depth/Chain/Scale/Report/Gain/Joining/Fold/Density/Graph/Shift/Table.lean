module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Signed

/-! Use each diagram's own signed breadth together with the supplied offset. Inside the retained window this one bounded table reads the exact formal word through any requested order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Frame Wide)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {κ : Type} {F : Frame κ} (o : F.Tables) (u : Wide) {ρ : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {p : Family ℕ X (Table.Map F.Tone)}

open Meet.Resolvent (Sequence)
open Meet.Weight (threshold)
open PowerSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {J : ℕ → ℝ} {d : ℕ → X}

def clipped (w J : ℕ → ℝ) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Family ℕ X (Table.Map F.Tone)) (j : ℤ) : Family ℕ X (Table.Map F.Tone) :=
  fun s => if (j.natAbs:ℝ) ≤ Meet.Weight.threshold w J s then Lag.Clock.signed R p j s else 0

theorem table (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (m : ∀ k, Lag.Clock.Motion l w J k R d v) (hf : Period.Forward l w J R v)
    (hp : BoundedCoeff l p) (htp : Translates l w d p (fun s => p (s+1))) :
    ∃ A : Family ℕ X (Table.Map Row), BoundedCoeff l A ∧
      Modulo l w v A (reference o u hρ p) ∧
      ∀ s n i, i ≤ n → ∀ (x : X) (a : ℤ) (z : Flow.Family),
        ((stamp F (a,z)).natAbs:ℝ) ≤ Meet.Weight.threshold w J s →
        A s i (fun _ => x) (a,z) =
          fee F u ρ (a,z) * coeff i (Read.word o u R p s n x a z) := by
  have h (up : Bool) : Period.Parallel l w v
      (fun i => clipped w J R p (Period.time up i)) (fun _ => p) := by
    have he : (fun i => clipped w J R p (Period.time up i)) =
        Period.sample w J R p up := by
      funext i s
      simp only [clipped,Period.time_abs,Period.sample,lagCut]
    rw [he]
    exact Period.parallel_sample m hf hp htp up
  obtain ⟨A,hA,hm,he⟩ := linear (D := clipped w J R p) (m 1).positive hρ
    (measurable_stamp F) (slope F u) (h true) (h false)
  let b := offset o u hρ X
  refine ⟨b + A,bounded_add (bounded_constant _) hA,(Modulo.refl _ b).add hm,?_⟩
  intro s n i hi x a z hj
  change b s i (fun _ => x) (a,z) + A s i (fun _ => x) (a,z) = _
  rw [he,clipped,ite_eq_left hj,Read.coeff_word o u R p s n x a z hi]
  exact coordinate o u hρ s i (fun _ => x) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift
end
