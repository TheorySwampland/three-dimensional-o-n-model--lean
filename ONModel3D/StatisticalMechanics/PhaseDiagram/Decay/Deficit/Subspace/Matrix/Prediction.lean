module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.RMS
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Surface

/-! Predicting the remaining one-column Appell table in the two-column expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Table.Partition
open Table.Moment (Bounded)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b B c : ℝ} {R r k f n : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {T : Finset (Fin f)} {l : Fin f → Fin M.B}

/-- The predicted Appell reading on the common front box. -/
def predicted (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (M : Mesh A R r p ε) {J : Type} [DecidableEq J] [Fintype J]
    (σ : SpinConfiguration N) (x : J → ↥M.box) : ℝ :=
  state (draw ν p σ) (removed (fun _ => True) (state ν.toMeasure) (scaled i j ν R M.box) x)

theorem predicted_bounded {J : Type} [DecidableEq J] [Fintype J] (x : J → ↥M.box) :
    Bounded (fun σ => predicted i j ν M σ x) := by
  unfold predicted
  rw [← appell_eq]
  have h (x : ↥M.box) : Bounded (scaled i j ν R M.box x) := signal_bound _ _ _ _ _
  exact ((appell_bounded _ h x).comp measurable_snd).kernel (draw ν p)

theorem predicted_ae (x : Fin n → ↥M.box) :
    (fun σ => predicted i j ν M σ x) =ᵐ[ν.toMeasure]
      appellPast i j ν R p (fun u => (x u).val) := by
  unfold predicted
  rw [← appell_eq]
  exact (predict_draw ν p (continuous_bound (Mirror.appell_continuous (fun u => (x u).val)))).symm

namespace Band

variable (D : Band M k b T l)

def lengthAt (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    {J : Type} [DecidableEq J] [Fintype J] (t : J → Fin f) (σ : SpinConfiguration N) : ℝ :=
  size (act (fun u => matrix M.box (D.masked (t u))) (predicted i j ν M σ))

theorem lengthAt_bounded {J : Type} [DecidableEq J] [Fintype J] (t : J → Fin f) :
    Bounded (D.lengthAt i j ν t) := by
  unfold lengthAt
  refine bounded_size fun x => ?_
  exact Bounded.sum _ fun y => (predicted_bounded y).const_mul _

def lengthBefore (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (t : Fin n → Fin f) (σ : SpinConfiguration N) : ℝ :=
  size (act (fun u => matrix M.box (D.before (t u))) (predicted i j ν M σ))

theorem lengthBefore_bounded (t : Fin n → Fin f) : Bounded (D.lengthBefore i j ν t) := by
  unfold lengthBefore
  refine bounded_size fun x => ?_
  exact Bounded.sum _ fun y => (predicted_bounded y).const_mul _

theorem rms_before (t : Fin n → Fin f) :
    rms ν.toMeasure (D.lengthBefore i j ν t) = squareNorm ν 2 (fun _ => M.box)
      (Mirror.Small.prediction i j ν R p (fun _ => origin p) (D.preSide ∘ t) (D.before ∘ t)) := by
  unfold rms squareNorm
  rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
  refine congrArg Real.sqrt (integral_congr_ae ?_)
  filter_upwards [ae_all_iff.mpr (predicted_ae (M := M) (i := i) (j := j) (ν := ν)
    (n := n))] with σ hσ
  rw [lengthBefore, size_sq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Terminal.domain_sum]
  refine sum_congr rfl fun x _ => congrArg (· ^ 2) ?_
  rw [show predicted i j ν M σ = fun y : Fin n → ↥M.box =>
    appellPast i j ν R p (fun u => (y u).val) σ from funext hσ]
  exact (rows_eq_act (fun u => D.before_support (t u))
    (fun y => appellPast i j ν R p y σ) x).symm

theorem finite_prediction (h : Control i j ν M k b c B) (hb : 1 ≤ b) (hc : 0 < c)
    (hr : 1+9*b ≤ r) (t : Fin n → Fin f) (hn : n ≤ 4*r) :
    rms ν.toMeasure (D.lengthAt i j ν t) ≤ ∏ u, D.price B c (t u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn₁
  · simp [rms, lengthAt, act, size, predicted, removed_empty, state]
  have hh : rms ν.toMeasure (D.lengthBefore i j ν t) ≤ D.preCost B c t := by
    rw [D.rms_before]
    exact (h n hn₁ hn _ _ _ (D.active_high t) (D.inactive_id t)).2
  let a := ∏ _ : Fin n, (1+9*b)
  have ha : 0 ≤ a := prod_nonneg fun _ _ => by linarith
  refine le_trans ?_ (D.trade hb hc hr t)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh ha)
  rw [← rms_scalar ha]
  refine rms_mono (D.lengthAt_bounded t) ((D.lengthBefore_bounded t).const_mul a) fun σ => ?_
  rw [lengthAt, abs_of_nonneg (size_nonneg _), D.act_split]
  exact size_act (fun u => (D.after_bound hb (t u)).transpose) _

theorem prediction (h : Control i j ν M k b c B) (hb : 1 ≤ b) (hc : 0 < c)
    (hr : 1+9*b ≤ r) {J : Type} [DecidableEq J] [Fintype J] (t : J → Fin f)
    (hn : Fintype.card J ≤ 4*r) :
    rms ν.toMeasure (D.lengthAt i j ν t) ≤ ∏ u, D.price B c (t u) := by
  let e := (Fintype.equivFin J).symm
  have he (σ) : D.lengthAt i j ν t σ = D.lengthAt i j ν (t ∘ e) σ := by
    let E : (J → ↥M.box) ≃ (Fin (Fintype.card J) → ↥M.box) := e.symm.arrowCongr (Equiv.refl _)
    rw [lengthAt, lengthAt, ← size_equiv E]
    refine congrArg size (funext fun x => ?_)
    refine (act_relabel e (fun u => matrix M.box (D.masked (t u)))
      (F := predicted i j ν M σ) (G := predicted i j ν M σ) (fun y => ?_) x).symm
    rw [predicted, predicted, ← appell_eq, ← appell_eq]
    exact congrArg _ (funext (appell_equiv _ _ e y))
  rw [funext he, ← e.prod_comp (fun u => D.price B c (t u))]
  exact D.finite_prediction h hb hc hr _ hn

end Band

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
