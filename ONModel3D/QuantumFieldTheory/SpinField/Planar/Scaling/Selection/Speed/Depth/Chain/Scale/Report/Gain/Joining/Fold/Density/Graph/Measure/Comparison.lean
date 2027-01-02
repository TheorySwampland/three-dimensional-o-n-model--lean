module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Shared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Short

/-! Split the approximate spatial displacement and the actual terminal reading at one conditioned panel, then return that entire panel to the original observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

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

open Network.Flow.Mark (Space)
open Reconcile.Dynamic (state dual physical)
open Lag (replace)
open Rebase (probeAt price)
variable {v : Flow.Family} {L : Space Direction →ₗ[Direction] Direction}
    {j' : ℕ} {c δ σ α : ℝ}

def Comparison (U : ℤ → Expansion ℕ A X) (V : ℕ → ℕ → List Signal.Mark → X → Direction)
    (b : Book κ) (ε : ℝ) (t : F.Tone) (s j : ℕ) (i : ℤ) (j' k : ℕ) (x : X)
    (g : Words t → Direction) (δ : ℝ) : Prop :=
  ∀ y, Ready ε t j' y → ∃ P : Profile.Panel A,
    (∀ z, ‖z‖ ≤ 1 → testNorm k 1 (Contact.probe b V (move i s) j' t z y -
      P.series (Profile.test U (move i s) (-(j':ℤ))) z) ≤ exp (-δ*j')) ∧
    testNorm k 1 (P.series (Profile.test U s (-(j:ℤ))) x - g y) ≤ exp (-δ*j')

theorem compare_norm (hs : Shared w J U R s k)
    (hi : (i.natAbs:ℝ) ≤ Meet.Weight.threshold w J s) (hi' : i.natAbs ≤ actual w J s)
    (hj : j ≤ actual w J s) (hj' : j' ≤ actual w J (move i s)) (he : (j':ℤ) = j+i)
    (P : Profile.Panel A) (y : X → Direction) (x : X) :
    testNorm k 1 (replace (argument R s i) y x - P.series (Profile.test U s (-(j:ℤ))) x) =
      testNorm k 1 (replace (argument R s i) y x - replace (argument R s i)
        (P.series (Profile.test U (move i s) (-(j':ℤ)))) x) := by
  refine Substitution.norm_eq fun d hd => ?_
  rw [map_sub,map_sub,(hs i hi hi' j j' hj hj' he P).series x d hd]

theorem compare_probe {g : Words t → Direction} (hc : Comparison U V b ε t s j i j' k x g δ)
    (hs : Shared w J U R s k) (hi : (i.natAbs:ℝ) ≤ Meet.Weight.threshold w J s)
    (hi' : i.natAbs ≤ actual w J s) (hj : j ≤ actual w J s)
    (hj' : j' ≤ actual w J (move i s)) (he : (j':ℤ) = j+i)
    (hx : ‖x‖ ≤ 1) (y : Words t) (hy : Ready ε t j' y) :
    testNorm k 1 (probeAt b V (move i s) j' t (argument R s i) x y - g y) ≤
      price (argument R s i) k * exp (-δ*j') + exp (-δ*j') := by
  obtain ⟨P,h₀,h₁⟩ := hc y hy
  refine (WordJet.Refine.triangle ..).trans (add_le_add ?_ h₁)
  rw [probeAt,compare_norm hs hi hi' hj hj' he]
  exact Rebase.difference _ (Real.exp_pos _).le h₀ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
