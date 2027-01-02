module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Rate
import Mathlib.Tactic.Positivity

/-! Choose one depth for all diagrams whose signed clock and size are in the logarithmic window. Only the words needed by a given program must be physically represented. -/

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

variable [Fintype κ] [DecidableEq κ]

def Uniform (l : Filter ℕ) (w : ℕ → ℝ) (U : ℤ → Expansion ℕ A X)
    (V : ℕ → ℕ → List Signal.Mark → X → Direction) (b : Book κ) (ε : ℝ)
    (o : F.Tables) (u : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)) : Prop :=
  ∀ k M : ℕ, ∀ B : ℝ, ∀ δ > (0:ℝ), ∀ᶠ d in atTop, ∀ᶠ s in l,
    let j := depth w d s
    ∀ v : Flow.Family, ∀ t : F.Tone, t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v →
    F.size t ≤ B*window w s → ∀ a : ℤ,
    let i := Flow.period F.ratio.val F.period v + a
    |(i:ℝ)| ≤ B*window w s → ∀ x : X, ‖x‖ ≤ 1 →
    ∀ L : Space Direction →ₗ[Direction] Direction, ∀ g : Words t → Direction,
      Comparison U V b ε t s j i (Duration.offset j i) k x g δ →
      (Contact.code b t).finish C (Contact.fill b t g) = L (state b L (dual b L) F v) →
      ∀ n ≥ k, AccurateAt w b L o u R p s n x k M a v

theorem uniform (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hu : Depth.Uniform l w 4) (hn : ∀ n, 0 ≤ w n)
    (hr : Meet.Trajectory.Growth l (fun s => layer (R s))) (hR : ∀ s, R s 0 = 0)
    (hline : ∀ k, ∀ᶠ s in l, Shared w J U R s k)
    (hc : 0 < c)
    (h : ∀ k : ℕ, ∀ σ > (0:ℝ), 4*σ ≤ c → ∃ D ≥ (1:ℝ), ∃ η > (0:ℝ), ∃ μ > (0:ℝ),
      ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ Meet.Weight.threshold w J s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (actual w J s),
        Perturb.Response V b ε u.val p s j t k η μ σ)
    (o : F.Tables) : Uniform l w U V b ε o u R p := by
  intro k M B δ hδ
  obtain ⟨σ,hσ,hc',_,hσ'⟩ := Substitution.small hc hδ
  obtain ⟨L,hL⟩ := eventually_atTop.1 (loss hσ hσ')
  obtain ⟨D,hD,η,hη,μ,hμ,hp⟩ := h k σ hσ hc'
  filter_upwards [windowed hw hJ hu hn hr B k M L hD (lt_min hσ hη) hμ hp] with d hd
  filter_upwards [hd,hline k] with s hs ht j v t h₀ h₁ a i hi x hx Z g hg he n hn'
  obtain ⟨hI,hj,hp',hT,hM⟩ := hs i hi _ h₁
  have hσ₁ := hT.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)))
  have hη₁ := hT.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)))
  exact response h₀ rfl hR hn' hx ht hI rfl (hp' t hI.size _ hI.inside) hη₁
    (hL _ hj _ hσ₁) hM hg he o

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
