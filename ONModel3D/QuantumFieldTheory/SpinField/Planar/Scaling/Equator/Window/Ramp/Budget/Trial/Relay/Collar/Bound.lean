module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

/-! Two estimates for the true sign-averaged prediction, at a trial
window and at its fixed enlargement, pay for the full magnetic trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos betaChi_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Plan.Scale

variable {ν μ η : State} {o : Site} {α C K N h x A B H : ℝ} {l d q r p : ℕ}
open Angle (evenLoss)

/-- A geometric square bound for the sign-averaged conditional law. -/
def Square (μ η : State) (o : Site) (l d p : ℕ) (A : ℝ) : Prop :=
  (∫ σ, evenLoss betaChi μ (move o (box d)) (move o (box l)) σ ^ p ∂η.toMeasure) ≤
    (A * ((l : ℝ) / d) ^ 2) ^ p

/-- Total variation of the conditional sign-averaged prediction. -/
def PredictionBound (ν μ η : State) (o : Site) (l d p : ℕ) (B : ℝ) : Prop :=
  (∫ σ, variation betaChi μ (move o (box d)) (move o (box l)) σ ^ p ∂η.toMeasure) ≤
    (B * (amplitude ν d / amplitude ν l)) ^ p

theorem bounds (a : Growth ν α C) (hl : 1 ≤ l) (hq : 1 ≤ q) (hq' : 4 * C * K ^ 2 ≤ q)
    (hd : q * l + 1 ≤ d) (hμ : FreeReference ν μ (move o (box d)))
    (hu : harmonic betaChi μ (move o (box d)) (move o (box l)) 1 ≤ 1 / 8)
    (hr : FirstRate ν o l (q * l) K) (hw : SecondRate ν o l d H)
    (hp : Even p) (hp' : p ≠ 0) (ha : 0 ≤ A) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (hm : Square μ η o l d p A) (hv : PredictionBound ν μ η o (q * l + 1) d p B) :
    EvenBounds ν μ η o l d p (A * C ^ 3) (predictionFactor C B H q) := by
  have h₁ := (Nat.le_mul_of_pos_left l hq).trans (Nat.le_of_succ_le hd)
  have h₂ := a.constant_pos
  refine ⟨⟨by positivity, by unfold predictionFactor; positivity⟩, ?_,
    deficit_rate a hl hq hd hμ (small a hl hq hq' hr μ) hu hw hp hp' hb hv⟩
  rw [mul_assoc A]
  exact le_trans hm (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (square_le_cost a hl h₁) ha) p)

open LayerBridge.Surface

variable {T J : Finset Site}

def constant (A B C H K : ℝ) :=
  factor (A * C ^ 3) (predictionFactor C B H (expansion C K)) (16384 * C ^ 2) H

theorem prepare (t : Level ν α C N h r x)
    (u : TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (a : FreeReference ν μ (move o (box (wallRadius r N α h x))))
    (hd : neighborhood (move o (box (wallRadius r N α h x))) ⊆ T)
    (hj : neighborhood T \ T ⊆ J) (hη : Updates betaChi T η)
    (hw : FirstRate ν o (trialRadius r N α h x) (wallRadius r N α h x) K)
    (hs : FirstRate ν o (2 * radius r N x) (wallRadius r N α h x) K)
    (hf : FirstRate ν o (trialRadius r N α h x) (expansion C K * trialRadius r N α h x) K)
    (hv : SecondRate ν o (trialRadius r N α h x) (wallRadius r N α h x) H)
    (hp : Even p) (hp' : p ≠ 0) (ha : 0 ≤ A) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (hm : Square μ η o (trialRadius r N α h x) (wallRadius r N α h x) p A)
    (ht : PredictionBound ν μ η o (expansion C K * trialRadius r N α h x + 1)
      (wallRadius r N α h x) p B) :
    Prepared ν μ η o T J α K N h x r
      (constant A B C H K ^ p * N ^ (-(epsilon α * h) / 4 * p)) := by
  have hl : 1 ≤ trialRadius r N α h x :=
    radius_pos t.inner t.large.le (t.start.trans t.order.1.le)
  exact Relay.prepare t u hk a hd hj hη hw hs hh hv hp hp' (bounds t.growth hl
    (expansion_pos t.growth.constant hk) (expansion_le C K) (fit_expansion t u hk) a
    ((hw.small t u hk le_rfl μ).trans (by norm_num)) hf hv hp hp' ha hb hh hm ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
end
