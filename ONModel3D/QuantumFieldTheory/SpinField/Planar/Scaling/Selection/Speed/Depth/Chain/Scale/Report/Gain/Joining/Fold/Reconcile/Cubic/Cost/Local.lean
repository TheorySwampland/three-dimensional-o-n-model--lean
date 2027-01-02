module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Cost.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Cost.Recover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The same physical pairing controls the full cut on both sides of a
word substitution. Only the fixed positive orders consume the radius loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Cost

open Network Contact Finset WordJet PowerSeries Real
open Network.Flow.Mark (Book)
open Cut.Program (gain gain_one)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {t : F.Tone} {r : Realization b t} {f g : Words t → Direction}
    {K δ σ H ε M V : ℝ} {j k L : ℕ}

def rate (κ : Type) [Fintype κ] (L : ℕ) (H K : ℝ) :=
  max (ceiling (2*K) (Cut.Wall.feeAt κ L H (2*K)))
    ((Fintype.card κ:ℝ)^2 * Cut.Wall.cost L H (2*K))

theorem rate_bounds (κ : Type) [Fintype κ] (L : ℕ) (H K : ℝ) :
    2*K ≤ rate κ L H K ∧ 4 ≤ rate κ L H K :=
  ⟨(ceiling_bounds _ _).1.trans (le_max_left ..),(ceiling_bounds _ _).2.1.trans (le_max_left ..)⟩

set_option maxHeartbeats 1200000 in
theorem local_bound (hw : (b.scheme (form t)).Bounded L H) (hK : 1 ≤ K) (hd : 0 ≤ δ)
    (hσ : 0 < σ) (hi : Initial b t ε j r f K δ) (hv : Contact.Valid b t ε j)
    (hp : (code b t).Paid (F.size t) (2*(2*rate κ L H K)) V)
    (hsmall : (δ + exp (-(4*σ)*j)) * Cut.Wall.feeAt κ L H (2*K) ≤ 1)
    (hm : 1 ≤ M) (hu : M ≤ gain k j σ)
    (hg : (M * Cut.Wall.feeAt κ L H (2*K))^k * 8 ≤ gain k j σ)
    (hf : Controlled t ε j k f K M) (hn : Near t ε j k f g (exp (-(4*σ)*j))) :
    testNorm k 1 ((code b t).finish C (fill b t f) - (code b t).finish C (fill b t g)) ≤
      exp (V * F.size t - σ*j) := by
  have hk := double hK
  obtain ⟨h₀,h₄⟩ := rate_bounds κ L H K
  have ht := hk.trans h₀
  have hη := (exp_pos (-(4*σ)*j)).le
  have he : exp (-(4*σ)*j) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hσ]) (Nat.cast_nonneg _))
  have hf₀ := original hK hd hη hi
  have hg₀ := changed hK hd hη he hi hn
  have hf₁ := hf.mono hK (by linarith only [hK] : K ≤ 2*K) hm le_rfl
  have hg₁ := controlled hK he hm hf hn
  have hgain := gain_one hσ.le k j
  have hnorm := hg.trans (le_mul_of_one_le_right (zero_le_one.trans hgain) ht)
  refine recover hp ht hσ.le
    (hf₀.sized hw hk (add_nonneg hd hη) hsmall hv h₀ h₄ hm hu hnorm hf₁)
    (hg₀.sized hw hk (add_nonneg hd hη) hsmall hv h₀ h₄ hm hu hnorm hg₁) ?_
  refine hf₀.successive hw hk (add_nonneg hd hη) hsmall hv h₀ hm hη
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hσ]) (Nat.cast_nonneg j)))
    (small_change hσ (sq_nonneg _) (Cut.Wall.cost_nonneg L H hk)
      (le_max_right _ _) (mul_nonneg
        (pow_nonneg (mul_nonneg (zero_le_one.trans hm)
          (zero_le_one.trans (Cut.Wall.fee_ge_one L H hk))) _) (by norm_num)) hg)
    hg₀ hf₁ hg₁ ?_
  intro w h
  exact (hn w h).trans (le_mul_of_one_le_right hη (one_le_pow₀ hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Cost
end
