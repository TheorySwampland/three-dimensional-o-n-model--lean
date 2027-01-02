module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Perturb.Initial

/-! Propagate a perturbation to the full program using the same real realization for the two sets of wall inverses. Restore the unit-radius coefficient only after multiplying the terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb

open Network Real Filter Finset WordJet PowerSeries
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Margin)
open Contact (Words Initial Valid Controlled Realization fill code)
open Cut.Program (gain gain_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone} {r : Realization b t} {f g : Words t → Direction}
    {j k L : ℕ} {K A B H M δ c σ ε : ℝ}

def ceiling (κ : Type) [Fintype κ] (L : ℕ) (H K : ℝ) :=
  max (Contact.ceiling K (Cut.Wall.feeAt κ L H K)) ((Fintype.card κ:ℝ)^2 * Cut.Wall.cost L H K)

theorem ceiling_le (κ : Type) [Fintype κ] (L : ℕ) (H K : ℝ) :
    K ≤ ceiling κ L H K :=
  (Contact.ceiling_bounds _ _).1.trans (le_max_left ..)

set_option maxHeartbeats 1500000 in
theorem step (hK : 1 ≤ K) (hσ : 0 < σ)
    (hw : (b.scheme (Contact.form t)).Bounded L H) (hv : Valid b t ε j)
    (hi : Initial b t ε j r f K (exp (-(4*σ)*j)))
    (hf : Controlled t ε j k f K M)
    (hg : ∀ w, Ready ε t j w → testNorm k 1 (f w-g w) ≤ exp (-(4*σ)*j))
    (hs : exp (-(4*σ)*j) * Cut.Wall.feeAt κ L H (2*K) ≤ 1)
    (hM : 1 ≤ M) (hm : M ≤ Cut.Program.gain k j σ)
    (hu : (M*Cut.Wall.feeAt κ L H (2*K))^k * 8 ≤ Cut.Program.gain k j σ)
    (hp : (code b t).Paid (F.size t) (2*(2*ceiling κ L H (2*K))) A) :
    |coeff k ((code b t).finish C (fill b t f)) - coeff k ((code b t).finish C (fill b t g))| ≤
      exp (A*F.size t - σ*j) := by
  let K₁ := 2*K
  let K₂ := ceiling κ L H K₁
  have hk : K ≤ K₁ := le_mul_of_one_le_left (zero_le_one.trans hK) one_le_two
  have hk₁ := hK.trans hk
  have hk' : K₁ ≤ K₂ := ceiling_le ..
  have hk₂ := hk₁.trans hk'
  have h₄ : 4 ≤ K₂ := (Contact.ceiling_bounds _ _).2.1.trans (le_max_left ..)
  have h₀ : exp (-(4*σ)*j) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
  obtain ⟨h₁,h₂⟩ := initial hi hK (exp_pos _).le h₀ hf hM hg
  have h₃ := hi.mono hK hk (exp_pos _).le
  have h₅ := hf.mono hK hk hM le_rfl
  have hh := hu.trans (le_mul_of_one_le_right (zero_le_one.trans (Cut.Program.gain_one hσ.le k j)) hk₂)
  have hx := h₃.sized hw hk₁ (exp_pos _).le hs hv hk' h₄ hM hm hh h₅
  have hy := h₁.sized hw hk₁ (exp_pos _).le hs hv hk' h₄ hM hm hh h₂
  refine hp.successive hk₂ hσ.le hx hy ?_
  have hfee := Cut.Wall.fee_ge_one (κ := κ) L H hk₁
  refine h₃.successive hw hk₁ (exp_pos _).le hs hv hk' hM (exp_pos (-(4*σ)*j)).le
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hσ]) (Nat.cast_nonneg j)))
    (Contact.small_change hσ (sq_nonneg _) (Cut.Wall.cost_nonneg L H hk₁)
      (le_max_right _ _) (mul_nonneg (pow_nonneg (mul_nonneg (zero_le_one.trans hM)
        (zero_le_one.trans hfee)) _) (by norm_num)) hu)
    h₁ h₅ h₂ ?_
  intro w hw'
  exact (hg w hw').trans (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hk₁))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Perturb
end
