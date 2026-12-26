module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Posterior

/-! Weighted prediction gains grow under additional observations. The earlier weight
can remain inside the expectation. See center/sequence.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Moderate.Record Information
open Moderate.Variance (Tame)

variable {N : ℕ+} {a b : Fin N} {T κ : Type} [Fintype T] [DecidableEq T]
  {H w : Config T N → ℝ} (hab : a ≠ b) (hH : Continuous H)
  {Q Q' : History T N} {F : (T → Spin N) → ℝ}

theorem tower_posterior (hF : Continuous F) (hQ : Adapted a b Q) (h : Levels Q)
    (hQ' : Adapted a b Q') (h' : Levels Q') (hs : ∀ σ, Q σ ⊆ Q' σ)
    (hw : Tame w) (ho : Observed a b Q w) :
    mean H (fun σ => w σ * posterior hab hH Q σ F) =
      mean H (fun σ => w σ * posterior hab hH Q' σ F) :=
  tower hab hH (hF.comp continuous_lower) hQ h hQ' h' hs hw ho

variable [Fintype κ] (D : Channel (T → Spin N) κ)

private theorem gain_piece (hF : Continuous F) (hQ : Adapted a b Q) (h : Levels Q)
    (hQ' : Adapted a b Q') (h' : Levels Q') (hs : ∀ σ, Q σ ⊆ Q' σ)
    (hw : Tame w) (hw0 : ∀ σ, 0 ≤ w σ) (ho : Observed a b Q w) (i : κ) :
    mean H (fun σ => w σ * (D.mass (posterior hab hH Q σ) i *
      D.lawAt (posterior hab hH Q σ) i F ^ 2)) ≤
    mean H (fun σ => w σ * (D.mass (posterior hab hH Q' σ) i *
      D.lawAt (posterior hab hH Q' σ) i F ^ 2)) := by
  let P := posterior hab hH Q
  let P' := posterior hab hH Q'
  let G (τ : T → Spin N) := D.prob i τ * F τ
  let y (σ : Config T N) := D.lawAt (P σ) i F
  let u (σ : Config T N) := w σ * (2 * y σ)
  let v (σ : Config T N) := w σ * y σ ^ 2
  have hG : Continuous G := (D.cont i).mul hF
  have hy : Tame y := lawAt_tame hab hH D h hF i
  have hu : Tame u := tame_mul hw (hy.const_mul _)
  have hv : Tame v := tame_mul hw hy.sq
  have hyo : Observed a b Q y :=
    posterior_observed hab hH hQ (fun e => D.lawAt e i F)
  have huo : Observed a b Q u := ho.mul (hyo.comp (fun t => 2 * t))
  have hvo : Observed a b Q v := ho.mul (hyo.comp (fun t => t ^ 2))
  have he (σ : Config T N) : w σ * (D.mass (P σ) i * D.lawAt (P σ) i F ^ 2) =
      u σ * P σ G - v σ * P σ (D.prob i) := by
    have hm : D.mass (P σ) i * y σ = P σ G := D.mass_mul _ _ _
    rw [← hm, show P σ (D.prob i) = D.mass (P σ) i from rfl]
    dsimp [u,v,y]
    ring
  have he' (σ : Config T N) : u σ * P' σ G - v σ * P' σ (D.prob i) ≤
      w σ * (D.mass (P' σ) i * D.lawAt (P' σ) i F ^ 2) := by
    have hm : D.mass (P' σ) i * D.lawAt (P' σ) i F = P' σ G := D.mass_mul _ _ _
    rw [← hm, show P' σ (D.prob i) = D.mass (P' σ) i from rfl]
    dsimp [u,v]
    linarith [mul_nonneg (mul_nonneg (hw0 σ) (D.mass_pos (P' σ) i).le)
      (sq_nonneg (D.lawAt (P' σ) i F - y σ))]
  have hh := mean_sub hH (tame_mul hu (posterior_tame hab hH h hG))
    (tame_mul hv (posterior_tame hab hH h (D.cont i)))
  have hh' := mean_sub hH (tame_mul hu (posterior_tame hab hH h' hG))
    (tame_mul hv (posterior_tame hab hH h' (D.cont i)))
  change mean H (fun σ => w σ * (D.mass (P σ) i * D.lawAt (P σ) i F ^ 2)) ≤ _
  simp only [he]
  rw [hh, tower_posterior hab hH hG hQ h hQ' h' hs hu huo,
    tower_posterior hab hH (D.cont i) hQ h hQ' h' hs hv hvo, ← hh']
  exact Variance.mean_tame_mono hH
    (tame_sub (tame_mul hu (posterior_tame hab hH h' hG))
      (tame_mul hv (posterior_tame hab hH h' (D.cont i))))
    (tame_mul hw (tame_mul (mass_tame hab hH D h' i) (lawAt_tame hab hH D h' hF i).sq)) he'

theorem gain_mono (hF : Continuous F) (hQ : Adapted a b Q) (h : Levels Q)
    (hQ' : Adapted a b Q') (h' : Levels Q') (hs : ∀ σ, Q σ ⊆ Q' σ)
    (hw : Tame w) (hw0 : ∀ σ, 0 ≤ w σ) (ho : Observed a b Q w) :
    mean H (fun σ => w σ * D.gain (posterior hab hH Q σ) F) ≤
      mean H (fun σ => w σ * D.gain (posterior hab hH Q' σ) F) := by
  have ht {L : History T N} (hl : Levels L) (i : κ) :=
    tame_mul hw (tame_mul (mass_tame hab hH D hl i) (lawAt_tame hab hH D hl hF i).sq)
  simp only [Channel.gain, Finset.mul_sum, mean_sum hH Finset.univ (ht h),
    mean_sum hH Finset.univ (ht h')]
  exact Finset.sum_le_sum fun i _ => gain_piece hab hH D hF hQ h hQ' h' hs hw hw0 ho i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
