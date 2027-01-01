module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Series

/-! Recover the shift of a logarithmic subtraction by comparing two commensurable changes of radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Drift

open Filter Module
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {b : ℕ → ℝ} {c : ℝ} {x m d : E}

theorem dual_limit [FiniteDimensional ℝ E] {u : ℕ → E}
    (h : ∀ μ : Dual ℝ E, Tendsto (fun j => μ (u j)) atTop (𝓝 (μ x))) :
    Tendsto u atTop (𝓝 x) := by
  let e := finBasis ℝ E
  have ht : Tendsto (fun j => e.equivFunL (u j)) atTop (𝓝 (e.equivFunL x)) :=
    tendsto_pi_nhds.mpr fun i => h (e.coord i)
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
    (e.equivFunL.symm.continuous.tendsto _).comp ht

omit [NormedSpace ℝ E] in
theorem phase_step (hc : 0 < c)
    (h : Tendsto (fun t => f (t*c) - f t) (𝓝[>] (0:ℝ)) (𝓝 d)) (n : ℕ) :
    Tendsto (fun t => f (t*c^n) - f t) (𝓝[>] (0:ℝ)) (𝓝 (n • d)) := by
  induction n with
  | zero =>
    simp only [pow_zero,mul_one,sub_self,zero_smul]
    exact tendsto_const_nhds
  | succ n ih =>
    have ht : Tendsto (fun t => t*c^n) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      have ha := Shrinks.radius (pow_pos hc n)
      exact tendsto_nhdsWithin_iff.mpr ⟨ha.tendsto,ha.pos⟩
    rw [succ_nsmul,add_comm (n • d)]
    simpa only [Function.comp_def,pow_succ,← mul_assoc,sub_add_sub_cancel] using (h.comp ht).add ih

theorem phase_limit {k n : ℕ} (hn : 0 < n)
    (hb : Tendsto b atTop (𝓝[>] (0:ℝ))) (hc : 0 < c)
    (he : ∀ j, b (j+k) = b j * c^n)
    (h : Tendsto (fun t => f (t*c) - f t) (𝓝[>] (0:ℝ)) (𝓝 d))
    (hx : Tendsto (fun j => f (b j*c) - j • m) atTop (𝓝 x)) :
    Tendsto (fun j => f (b j) - j • m) atTop (𝓝 (x - (k/n:ℝ) • m)) := by
  have ht : Tendsto (fun j => f (b j) - j • m) atTop (𝓝 (x-d)) := by
    refine (hx.sub (h.comp hb)).congr fun j => ?_
    simp only [Function.comp_apply]
    abel
  have hu : Tendsto (fun j => f (b j*c^n) - f (b j)) atTop (𝓝 (k • m)) := by
    have hs := (ht.comp (tendsto_add_atTop_nat k)).sub ht
    rw [sub_self] at hs
    have hv := hs.add_const (k • m)
    rw [zero_add] at hv
    refine hv.congr fun j => ?_
    simp only [Function.comp_apply,he,add_nsmul]
    abel
  have hd := tendsto_nhds_unique ((phase_step hc h n).comp hb) hu
  have hn' : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hh : d = (k/n:ℝ) • m := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ k] at hd
    rw [div_eq_inv_mul,← smul_smul,← hd,inv_smul_smul₀ hn']
  rwa [← hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Drift
end
