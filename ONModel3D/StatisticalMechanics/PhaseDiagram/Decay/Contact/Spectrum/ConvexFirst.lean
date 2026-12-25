module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum.Convex

/-! The response in the field against its tangent at zero field, the first comparison
of plateau/score.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (value labels)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j : Fin N}
  {f : I → ℝ} {S : Finset I} {t : ℝ}

/-- The insertion of `l` equal positive labels in the field. -/
theorem insertion_eq (hij : i ≠ j) (S : Finset I) (f : I → ℝ) (l : ℕ) (ht : 0 < t) (x : I) :
    corr (gibbs (exchange u v J)) (fun σ => coord i j (σ x) ^ l *
      (Real.exp (t * √2 * part i S f σ) : ℂ)) / tiltMass (gibbs (exchange u v J)) i S f t =
      (t / √2) ^ l * (load u v J i j ((t ^ 2 / 2) • cut S f) (cut S f) (List.replicate l (dot x)) [] /
        load u v J i j ((t ^ 2 / 2) • cut S f) (cut S f) [] []) := by
  have hy : 0 < t / √2 := div_pos ht (by positivity)
  have hsq : (t / √2) ^ 2 = t ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have h1 : corr (gibbs (exchange u v J)) (fun σ => coord i j (σ x) ^ l *
      (Real.exp (t * √2 * part i S f σ) : ℂ)) =
      load u v J i j (field S f t) (field S f t) (List.replicate l (dot x)) [] := by
    rw [corr_gibbs, load]
    refine congrArg (fun F => (cmean (exchange u v J) F).re) (funext fun σ => ?_)
    rw [loaded, field_value, Complex.ofReal_exp]
    simp [labels, coord_eq]
  rw [h1, mass_eq i j, field, load_common hij _ _ _ hy, load_common hij _ _ _ hy, hsq,
    List.length_replicate, List.length_nil, pow_zero, one_mul, mul_div_assoc]

/-- The tables with one label of the window and equal labels at one site. -/
theorem window_table (hij : i ≠ j) (S : Finset I) (f : I → ℝ) (l : ℕ) (x : I) :
    load u v J i j 0 (cut S f) (cut S f :: List.replicate l (dot x)) [] =
      corr (gibbs (exchange u v J)) (fun σ => coord i j (σ x) ^ l * wave i j S f σ *
        conj (wave i j S f σ) ^ (l + 1)) / (l + 1).factorial := by
  rw [load_zero' hij, corr_gibbs]
  refine congrArg₂ (fun F r => (cmean (exchange u v J) F).re / r) (funext fun σ => ?_) (by simp)
  simp only [labels, wave_eq, coord_eq]
  simp
  ring

theorem site_table (hij : i ≠ j) (S : Finset I) (f : I → ℝ) (l : ℕ) (x : I) :
    load u v J i j 0 (cut S f) (List.replicate l (dot x)) [] =
      corr (gibbs (exchange u v J)) (fun σ => coord i j (σ x) ^ l *
        conj (wave i j S f σ) ^ l) / l.factorial := by
  rw [load_zero' hij, corr_gibbs]
  refine congrArg₂ (fun F r => (cmean (exchange u v J) F).re / r) (funext fun σ => ?_) (by simp)
  simp [labels, wave_eq, coord_eq]

theorem loss_eq (hij : i ≠ j) (S : Finset I) (f : I → ℝ) (x : I) :
    loss (gibbs (exchange u v J)) i j S f x = load u v J i j 0 (cut S f) [cut S f] [] *
      load u v J i j 0 (cut S f) [dot x] [] - load u v J i j 0 (cut S f) [cut S f, dot x] [] := by
  have h := window_table (u := u) (v := v) (J := J) hij S f 1 x
  rw [loss, level_eq hij, reach_eq hij]
  rw [show [cut S f, dot x] = cut S f :: List.replicate 1 (dot x) from rfl, h]
  norm_num [Nat.factorial]

variable (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)

include hij hJ

theorem load_pos {p q : I → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {s : ℝ} (hs : 0 ≤ s) :
    0 < load u v J i j (s • p) q [] [] :=
  one_pos.trans_le (one_le_load hij hJ (smul_nonneg hs hp) hq)

/-- The first comparison. The left side is the tangent at zero field. -/
theorem first (hf : ∀ x, 0 ≤ f x) (ht : 0 < t) (x : I) :
    t / √2 * (reach (gibbs (exchange u v J)) i j S f x -
      t ^ 2 / 2 * loss (gibbs (exchange u v J)) i j S f x) ≤
    corr (gibbs (exchange u v J)) (fun σ => coord i j (σ x) ^ 1 *
      (Real.exp (t * √2 * part i S f σ) : ℂ)) / tiltMass (gibbs (exchange u v J)) i S f t := by
  have : Nonempty I := ⟨x⟩
  have hg := cut_nonneg (S := S) hf
  have hpos := fun s hs => load_pos (u := u) (v := v) hij hJ hg hg (s := s) hs
  have hc := quotient_convex (u := u) (v := v) hij hJ hg hg (dot_nonneg x) (P := []) (by simp) hpos
  have hd : HasDerivAt (quotient u v J i j (cut S f) (cut S f) (dot x) [])
      (-loss (gibbs (exchange u v J)) i j S f x) 0 := by
    refine ((deriv_load u v J i j (cut S f) (cut S f) [dot x] [] 0).div
      (deriv_load u v J i j (cut S f) (cut S f) [] [] 0) (hpos 0 le_rfl).ne').congr_deriv ?_
    rw [zero_smul, load_one hij, loss_eq hij]
    ring
  have h := tangent_convex hc hd (s := t ^ 2 / 2) (by positivity)
  rw [insertion_eq hij S f 1 ht x, pow_one]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos ht (by positivity)).le
  have h0 : quotient u v J i j (cut S f) (cut S f) (dot x) [] 0 =
      reach (gibbs (exchange u v J)) i j S f x := by
    rw [quotient, zero_smul, load_one hij, div_one, reach_eq hij]
  rw [h0] at h
  have h1 : quotient u v J i j (cut S f) (cut S f) (dot x) [] (t ^ 2 / 2) =
      load u v J i j ((t ^ 2 / 2) • cut S f) (cut S f) (List.replicate 1 (dot x)) [] /
        load u v J i j ((t ^ 2 / 2) • cut S f) (cut S f) [] [] := rfl
  rw [← h1]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
