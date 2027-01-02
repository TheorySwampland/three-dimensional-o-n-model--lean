module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Uniform

/-! Keep the area, the same clock and all allowed words together at the new depth. Completion affects only those labels that the measured diagrams will never inspect. -/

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


open Network.Flow.Mark (Leg token)
open QFTInfra.Foundation (Point)
variable {P : ℕ} {z : Point 2} {O O' : Multiset Flow.Mark.Leg → Prop}
    {L' : Space Direction →ₗ[Direction] Direction}
    {T : ℕ → List Signal.Mark → Profile.Panel A}
    {A₀ : FormalMultilinearSeries ℝ X X}
local notation "V₀" => Profile.sample T U

variable [Fintype κ] [DecidableEq κ] {M : ℕ} {t₀ : F.Tone}
    {y : Point 2} {d : ℝ}

def Access (w : ℕ → ℝ) (U : ℤ → Expansion ℕ A X)
    (T : ℕ → List Signal.Mark → Profile.Panel A) (b : Book κ) (ε : ℝ)
    (o : F.Tables) (u : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone))
    (s j k M : ℕ) (B δ : ℝ) : Prop :=
  ∀ v : Flow.Family, ∀ t : F.Tone, t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v →
    F.size t ≤ B → ∀ a : ℤ,
    let i := Flow.period F.ratio.val F.period v + a
    |(i:ℝ)| ≤ B → ∀ x : X, ‖x‖ ≤ 1 →
    ∀ L : Space Direction →ₗ[Direction] Direction, ∀ g : Words t → Direction,
      Comparison U (Profile.sample T U) b ε t s j i (Duration.offset j i) k x g δ →
      (Contact.code b t).finish C (Contact.fill b t g) = L (state b L (dual b L) F v) →
      ∀ n ≥ k, AccurateAt w b L o u R p s n x k M a v

def Tested (U : ℤ → Expansion ℕ A X)
    (T : ℕ → List Signal.Mark → Profile.Panel A) (b : Book κ) (ε : ℝ)
    (s j k : ℕ) (x : X) (t₀ : F.Tone) (B δ : ℝ) (L : Space Direction →ₗ[Direction] Direction)
    (O : Multiset Flow.Mark.Leg → Prop) (P : ℕ) : Prop :=
  ∀ v t z a, Scope t₀ t z a v B →
    let i := Flow.period F.ratio.val F.period v + a
    Witness U (Profile.sample T U) b ε t s j i (Duration.offset j i) k x z L O P δ

theorem Access.single (h : Access w U T b ε o u R p s j k M B δ)
    (hf : Fit F) (hs : Scope t₀ t z a v B) (hx : ‖x‖ ≤ 1)
    (hp : ∀ s j y z, List.Perm y z → V₀ s j y = V₀ s j z)
    (hr : Route F z a L L' O O' P)
    (ht : Tested U T b ε s j k x t₀ B δ L O P)
    (ha : ∀ i : ℤ, |(i:ℝ)| ≤ B → ∀ P : Profile.Panel A,
      Aligned P U s j (move i s) (Duration.offset j i) k (argument R s i)) :
    ∃ Z, Agrees L' Z O' P ∧ ∀ n ≥ k, AccurateAt w b Z o u R p s n x k M a v := by
  let i := Flow.period F.ratio.val F.period v + a
  let f := Substitution.remaining V₀ (move i s) (Duration.offset j i) t (argument R s i) x
  let Z := complete L' O' P (unit F v) f
  refine ⟨Z,agrees L' O' P (unit F v) f,h v t hs.label hs.size a hs.clock x hx Z _
    ((ht _ _ _ _ hs).comparison hr rfl (hp _ _) (ha _ hs.clock)) ?_⟩
  exact finish b Z hf hs.label

theorem Access.applied (h : Access w U T b ε o u R p s j k M B δ)
    (hf : Fit F) (hx : ‖x‖ ≤ 1)
    (hp : ∀ s j y z, List.Perm y z → V₀ s j y = V₀ s j z)
    (ht : Tested U T b ε s j k x t₀ B δ L (Old b t₀ ε j y d) P)
    (ha : ∀ i : ℤ, |(i:ℝ)| ≤ B → ∀ P : Profile.Panel A,
      Aligned P U s j (move i s) (Duration.offset j i) k (argument R s i)) :
    Applied w b L o u R p s x k M t₀ ε j y d B P :=
  ⟨fun _ _ hs => h.single hf hs hx hp (ordinary F L (Old b t₀ ε j y d) P) ht ha,
    fun _ _ z a hs => h.single hf hs hx hp (moved F L (Old b t₀ ε j y d) P z a) ht ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
