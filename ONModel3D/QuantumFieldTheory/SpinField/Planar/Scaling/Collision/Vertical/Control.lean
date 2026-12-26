module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Held
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Tensor

/-! Uniform estimates for any exterior functional with a fixed
reflection bound. The mark is split before averaging the short leg,
which keeps the two replicas independent in the resulting square. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter
open Cloud (Stage cluster spot atom)
open Lower (Lowers mix spread phase)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ c ε m : ℝ} {b : ℕ → ℝ}

private theorem scaled_small {ι : Type*} {L : Filter ι} {g u : ι → ℝ}
    (hg : Tendsto g L (𝓝 0)) (hu : ∃ M : ℝ, ∀ᶠ p in L, |u p| ≤ M)
    (K : ℝ) (hε : 0 < ε) : ∀ᶠ p in L, g p * u p * K ≤ ε^2 := by
  obtain ⟨M,hM⟩ := hu
  have ht := (hg.abs.mul_const M).mul_const |K|
  rw [abs_zero,zero_mul,zero_mul] at ht
  filter_upwards [hM,ht.eventually_le_const (sq_pos_of_pos hε)] with p h₁ h₂
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (abs_nonneg _)).trans h₂

theorem site_error (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hc : 0 < c)
    (o : Bool) (i j : ℕ) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in sample Δ, ∀ f : Form, Bounded ν z c K p.1.2 f →
      |f (splitDiff o (spot 0 p.1.2) i j p.2) / price Δ p.1.2 p.2| ≤ ε := by
  have ht := scaled_small (defect_limit h hg hb hc j) (loss_bound h hg hu hc i) K hε
  filter_upwards [ht,(sample_stage Δ).eventually (held_spot hc),held_site Δ hc]
    with p hp hs hi f hf
  have hr := hf _ (held_splitDiff hs hi o i j)
  rw [square_split h.toRegular] at hr
  rw [weighted,loss_scale] at hp
  apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs,div_eq_mul_inv,mul_pow]
  apply (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans
  exact le_trans (le_of_eq (by ring)) hp

theorem split_error (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hc : 0 < c)
    (o : Bool) (i j : ℕ) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |Cloud.sum (mix Δ p.1 p.2) (fun l => f (splitDiff o (spot 0 p.2) i j l))| ≤ ε := by
  have ht := sample_iff.mp (site_error h hg hu hb hc o i j K hε)
  filter_upwards [Lower.spread_card_pos,
    Lower.spread_all (P := fun r a => ∀ l ∈ (Lower.zone Δ r).sites a.2,
      ∀ f : Form, Bounded ν z c K a f →
        |f (splitDiff o (spot 0 a) i j l) / price Δ a l| ≤ ε) ht] with p hp he f hf
  rw [Lower.sum_mix, ← sub_zero (Lower.mean _ _)]
  refine Lower.mean_close hp fun r hr => ?_
  rw [sub_zero,Lower.sum_short]
  exact Ring.abs_avg_le_of_forall fun l hl => he r hr l hl f hf

theorem reduced_error (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (hc : 0 < c)
    (o : Bool) (i j : ℕ) (hl : Lowers ν z Δ c i m) (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in spread, ∀ f : Form, Bounded ν z c K p.2 f →
      |f (separate o (spot 0 p.2) (mix Δ p.1 p.2) i j) -
        m * f (core o (spot 0 p.2) (i-1) (j+1))| ≤ ε := by
  have he : 0 ≠ Lower.image c := by
    intro h0
    have he := congrFun h0 0
    rw [Lower.image_apply,Pi.zero_apply] at he
    linarith only [he,hc]
  have hP := (Cloud.smooth_spot 0).replicate (j+1)
  have ht := (hP.one_collision hP le_rfl h hg hb (w := Lower.wall c) he).mono_left Cloud.cluster_le
  have hb' : ∃ M : ℝ, ∀ᶠ p in spread, |gain ν z c p.2 j (spot 0 p.2) (spot 0 p.2)| ≤ M := by
    refine ⟨|b (j+1) * powerKernel Δ 0 (Lower.image c) ^ (j+1)| + 1,?_⟩
    have hts := (ht.comp Lower.spread_snd).abs
    simpa only [gain,List.replicate_succ,Lower.wall,Lower.image,Function.comp_apply] using
      hts.eventually_le_const (lt_add_one _)
  have hs := scaled_small hl hb' K hε
  filter_upwards [hs,Lower.spread_snd.eventually (held_spot hc),held_mix Δ hc]
    with p hp hx hv f hf
  have he' := hf _ ((held_separate hx hv o i j).sub ((held_core hx o (i-1) (j+1)).smul m))
  rw [square_separate h.toRegular, map_sub, map_smul, smul_eq_mul, mul_comm (gain ..)] at he'
  apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  exact he'.trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
