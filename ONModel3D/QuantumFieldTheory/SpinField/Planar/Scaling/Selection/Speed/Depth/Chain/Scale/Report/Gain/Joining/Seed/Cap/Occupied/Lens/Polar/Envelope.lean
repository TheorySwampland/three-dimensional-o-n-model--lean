module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar.Priced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the unsmeared Euclidean kernel before choosing a test. This
permits several external tests with overlapping supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Network Network.Flow Spherical Finset
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Config)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw (Priced)
open Real (exp)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b : Mark.Book κ} {ξ : Wide} {η r A C Δ D : ℝ}

namespace Spherical.Pressure.Hard

def Pointwise (K : Kernel 2) : Prop :=
  ∀ n (c : Fin n → Fin 2), ∃ B ≥ (0:ℝ), ∀ x : Config 2 n,
    Function.Injective x → |K n c x| ≤ B * majorant (5/4) x

theorem pointwise (M : Model F) (p : Grade.Raw l b ξ C A Δ)
    (hf : Fit F) (hr : 0 < r) (hu : r ≤ 1) (hR : 1 ≤ M.radius)
    (hs : shift M ≤ 1/4) (hd : 0 ≤ p.δ) (he : p.δ ≤ 1) (hD : 0 < D)
    (hp : ∀ {I : Type} (u : I → Atlas.Space) (S : Finset I), Priced p M u r S D) :
    Pointwise p.K := by
  intro n c
  refine ⟨D * exp M.loss * (tax M r)^n,
    mul_nonneg (mul_pos hD (Real.exp_pos _)).le (pow_nonneg (tax_pos M hr).le _),?_⟩
  intro x hx
  let a := adapt M x r
  have hv := adapt_valid M c x hr hu hR hx
  have hl (i) : M.guard*(a i).val ≤ 1 := by
    unfold a
    linarith only [adapt_small M x hr hx i,hu]
  have ha (i) : (a i).val ≤ r := (tick_le M (mul_pos hr (nearest_pos hx i))).trans
    (mul_le_of_le_one_right hr.le (nearest_upper x i))
  let U := ∏ i, conversion p.δ (a i) (x i)
  have hU : 0 < U := prod_pos fun _ _ => conversion_pos ..
  have h₁ : (∏ i, (r/(a i).val)^shift M) * U ≤
      ((factor M/r)^((5:ℝ)/4))^n * majorant (5/4) x := by
    unfold U
    rw [← prod_mul_distrib]
    have ht := prod_le_prod₀ (s := (univ : Finset (Fin n)))
      (fun i _ => mul_nonneg (Real.rpow_nonneg (div_nonneg hr.le (a i).property.le)
        (shift M)) (conversion_pos p.δ (a i) (x i)).le)
      (fun i _ => pay M hr hu hd he hs _ (nearest_pos hx i) (nearest_upper x i) (x i))
    simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,majorant] using ht
  rw [← original M c x a p hf hv.2.1 hl hx,abs_mul,abs_of_pos hU]
  refine (mul_le_mul_of_nonneg_left ((hp _ _).2 _ hv) hU.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (price_bound M c x a hr hu ha)
    hD.le) hU.le).trans ?_
  have hm := M.cost_pos
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ D * (exp M.loss * (M.cost*exp M.loss)^n) by positivity)).trans_eq ?_)
  · unfold U
    ring
  simp only [tax,mul_pow]
  ring

end Spherical.Pressure.Hard

namespace Seed.Cap.Occupied.Lens

open Spherical.Pressure

theorem polar_envelope (l : Grade.Gain F o) (b : Mark.Book κ)
    (hf : Fit F) (he : F.ends = b.ends) (hη : 0 < η) (hu : η ≤ 1)
    (ξ : Wide) (hξ : ξ.val ≤ polarTolerance F b η) (C A Δ : ℝ) :
    ∀ p : Grade.Raw l b ξ C A Δ, 0 ≤ p.δ → p.δ ≤ 1 → Hard.Pointwise p.K := by
  obtain ⟨M,hR,hs,D,hD,hp⟩ := polar_priced l b hf he hη hu ξ hξ C A Δ
  exact fun p hd hd' => Hard.pointwise M p hf (by norm_num : (0:ℝ) < 1/8)
    (by norm_num) hR hs hd hd' hD (hp p)

end Seed.Cap.Occupied.Lens
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
