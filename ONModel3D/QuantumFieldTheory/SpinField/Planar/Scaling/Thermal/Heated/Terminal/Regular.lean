module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Sample

/-! Terminal stencils for the actual contracted configurations. A
single bound on their length and price works for every local word
and for every sufficiently small separation exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

open Heat Filter Set

variable {P : FieldLaw 2} {Δ s r d b : ℝ} {N : ℕ}

private theorem normalize (x : Table N s) (hΔ : 0 ≤ Δ) (hs : 1 ≤ s)
    (hden : s ^ (-(3:ℝ)) ≤ x.denominator P) :
    (size x Δ)⁻¹ ∈ Icc (0:ℝ) (s ^ (3:ℝ)) ∧
      (size x Δ * x.denominator P)⁻¹ ∈ Icc (0:ℝ) (s ^ (3:ℝ)) := by
  have hp := zero_lt_one.trans_le hs
  have hz := (Real.rpow_pos_of_pos hp _).trans_le hden
  have hu := size_ge x hΔ
  have hu' := zero_lt_one.trans_le hu
  refine ⟨⟨by positivity,(inv_le_one_of_one_le₀ hu).trans
    (Real.one_le_rpow hs (by norm_num))⟩,by positivity,?_⟩
  rw [inv_le_comm₀ (by positivity) (by positivity),← Real.rpow_neg hp.le]
  exact hden.trans (le_mul_of_one_le_left hz.le hu)

theorem regular (h : Heated.Expansion P Δ) (hg : Relative (Reheat.profile P))
    (hΔ : 0 ≤ Δ) (N : ℕ) (hb : 0 < b) :
    ∃ (m : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ᶠ s : ℝ in atTop,
      ∀ x : Table N s, (∀ j, ‖x.x j‖ ≤ N+2) → ∀ i : Fin (2*x.n),
      ∀ d : ℝ, (∀ j k, j ≠ k → d ≤ dist (x.x j) (x.x k)) →
        s ^ (-(N:ℝ)) ≤ s ^ (-b) * d →
        Residual (plain x P Δ i (s ^ (-b))) (marked x P Δ i (s ^ (-b))) s m K := by
  obtain ⟨D,horder⟩ := h N
  let J := max 1 ((3+D+13)/(b/2))
  have hJ : 1 ≤ J := le_max_left ..
  have hpay : 3+D+13 ≤ b/2*J := (div_le_iff₀' (half_pos hb)).mp (le_max_right ..)
  obtain ⟨m,K,R,ε,hK,hε,ht⟩ := horder J hJ
  refine ⟨m+m,K*K,one_le_mul_of_one_le_of_one_le hK hK,?_⟩
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (4*K), eventually_far N,
    eventually_ge_atTop (R / margin N), Table.lower hg N, ht,
    (tendsto_rpow_neg_atTop (half_pos hb)).eventually_le_const hε,
    (tendsto_rpow_atTop (half_pos hb)).eventually_ge_atTop (span N)]
    with s hs hsK hf hsR hz htest hsε hspan x hx i d hsep hcut
  have hp := zero_lt_one.trans hs
  have hr : s ^ (-b) ∈ Ioc (0:ℝ) 1 := ⟨by positivity,
    Real.rpow_le_one_of_one_le_of_nonpos hs.le (neg_nonpos.mpr hb.le)⟩
  have hw : span N * s ^ (-b) ≤ s ^ (-(b/2)) := by
    refine (mul_le_mul_of_nonneg_right hspan (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp,show b/2 + -b = -(b/2) by ring]
  have hw' := hw.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hs.le (neg_nonpos.mpr (half_pos hb).le))
  let y := shrink x i hs.le hr.1 hsep hcut
  have hfit := placement hs.le hf ((div_le_iff₀' (margin_pos N)).mp hsR) hr hw' hx i hsep hcut
  obtain ⟨hA,hU⟩ := htest y (inside hx i hr) _ i 0 _ hfit (by simpa using hw.trans hsε)
  simp only [pow_zero,one_mul] at hA hU
  have hden := (Real.rpow_pos_of_pos hp _).trans_le (hz x)
  have hsize := zero_lt_one.trans_le (size_ge x hΔ)
  obtain ⟨hl,hu⟩ := normalize x hΔ hs.le (hz x)
  refine synchronize hs.le hK hsK hJ (mul_pos (zero_lt_one.trans_le (one_le_span N)) hr.1)
    hw hpay hl hu (fun j => ?_) (fun j => ?_) hU hA
  · rw [plain_eq hs.le hr.1 hsep hcut i j P Δ,inv_mul_cancel_left₀ hsize.ne']
  rw [marked_eq hs.le hr.1 hsep hcut i j P Δ hden,
    inv_mul_cancel_left₀ (mul_pos hsize hden).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal
