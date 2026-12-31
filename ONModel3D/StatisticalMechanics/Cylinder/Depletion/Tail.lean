module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Trial

/-! The factor lost to path normalization is exactly the inverse
of the lower cutoff on the field at its starting site. A transverse
tail with exponent P + W therefore gives an exponent P. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion

open MeasureTheory Sign

variable {I : Type} [AddCommGroup I] [Fintype I] [DecidableEq I] {N : ℕ+}
    {b : Fin N} {β h τ ε δ C W P : ℝ} {p : Site →+ I} {i : I} {d n : ℕ}

theorem tail (hβ : 0 < β) (hh : 0 < h) (hτ : 0 < τ)
    (hp : Set.InjOn p (box (5*n) : Set Site)) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hC : d * C ≤ δ * n) (hδ : 0 < δ) (hε : 1000000*δ ≤ ε)
    (hs : Exchange N β b)
    (hx : ∀ k : Fin 3,
      (∫ σ, excess β (2*(τ*n)) n d k p i (δ*d) (fun x => |(σ x).val b|)
        ∂Ghost.law N β p h) ≤ Real.exp (-(P+W)*n) ∧
      (∫ σ, excess β (2*(τ*n)) n 1 k p i C (fun x => |(σ x).val b|)
        ∂Ghost.law N β p h) ≤ Real.exp (-(P+W)*n)) (j : I) :
    (Ghost.law N β p h).real {σ | Real.exp (-W*n) ≤ Sign.field β p h σ j ∧
      ε*(n:ℝ)^7 < gap β p h τ n i j σ} ≤ (3000/ε)*Real.exp (-P*n) := by
  let F := loss β (2*(τ*n)) n d p i δ C
  let G (σ : I → Spin N) := charge β p h j F |axis σ|
  let w := Real.exp (-W*n) * (ε / 500)
  have hε' : 0 < ε := (mul_pos (by norm_num : (0:ℝ) < 1000000) hδ).trans_le hε
  have hw : 0 < w := by unfold w; positivity
  have hc : Continuous F := continuous_loss ..
  have hf : ∀ x, 0 ≤ F x := loss_nonneg _ _ _ _ _ _ _ _
  have hG : 0 ≤ᵐ[Ghost.law N β p h] G :=
    ae_of_all _ fun _ => charge_nonneg hβ.le hh.le hf _
  have hi : Integrable G (Ghost.law N β p h) :=
    ((continuous_charge hc).comp continuous_abs_axis).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hm := hs p h hh j F hc hf (loss_anti hβ.le ..)
  refine le_trans (b := (Ghost.law N β p h).real {σ | w ≤ G σ}) (measureReal_mono ?_) ?_
  · exact fun _ hσ => trigger hβ hh hτ hp hd hdn hC hδ hε hσ.1 hσ.2
  apply le_of_mul_le_mul_left _ hw
  refine (mul_meas_ge_le_integral_of_nonneg hG hi w).trans
    ((hm.trans (integral_loss hx)).trans_eq ?_)
  unfold w
  rw [show -(P+W)*n = -W*n + -P*n by ring,Real.exp_add]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion
