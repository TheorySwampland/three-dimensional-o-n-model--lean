module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Perturb.Response
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pass the mixed measurements through the genuine contact program and its local Gram inverses, then sum the signed errors through the prescribed degree. -/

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

theorem loss (hσ : 0 < σ) (hδ : 8*σ ≤ δ) :
    ∀ᶠ j : ℕ in atTop, ∀ a : ℝ, a ≤ exp (σ*j) →
      a*exp (-δ*j) + exp (-δ*j) ≤ exp (-(4*σ)*j) := by
  have h : Tendsto (fun j : ℕ => exp (σ*j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hσ)
  filter_upwards [h.eventually_ge_atTop 2] with j hj a ha
  have hs : a + 1 ≤ exp (σ*j) * exp (σ*j) := by
    refine le_trans (b := 2*exp (σ*j)) ?_ (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le)
    linarith only [hj,ha]
  rw [← add_one_mul]
  refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:=ℝ) j),
    mul_nonneg hσ.le (Nat.cast_nonneg (α:=ℝ) j)]

variable [Fintype κ] [DecidableEq κ]

theorem response (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (hperiod : Flow.period F.ratio.val F.period v + a = i)
    (hR : ∀ s, R s 0 = 0) (hn : k ≤ n) (hx : ‖x‖ ≤ 1)
    (hs : Shared w J U R s k) (hw : Duration.Interval w J s j i D (F.size t))
    (he : j' = Duration.offset j i)
    (hp : Perturb.Response V b ε u.val p (move i s) j' t k η μ σ)
    (hT : price (argument R s i) k ≤ exp (η*j'))
    (hcost : price (argument R s i) k * exp (-δ*j') + exp (-δ*j') ≤ exp (-(4*σ)*j'))
    {M : ℕ} (hM : ((k:ℝ)+1)*(2*exp (-μ*j')) ≤ w s^M)
    {g : Words t → Direction} (hc : Comparison U V b ε t s j i j' k x g δ)
    (hg : (Contact.code b t).finish C (Contact.fill b t g) = L (state b L (dual b L) F v))
    (o : F.Tables) : AccurateAt w b L o u R p s n x k M a v := by
  subst j'
  have h := hp _ (Lag.Ordinary.argument_zero hR s i) hT x hx g (fun y hy =>
    (compare_probe hc hs hw.allowed hw.first hw.last (mem_Icc.mp hw.inside).2 hw.time hx y hy).trans hcost)
  refine sum_bound hM fun d hd => ?_
  rw [Read.coordinate o u R p s n x a (hd.trans hn) ht,hperiod,← hg]
  exact h d hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
