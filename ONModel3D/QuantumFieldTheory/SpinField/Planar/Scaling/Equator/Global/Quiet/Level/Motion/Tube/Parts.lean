module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Phase
import Mathlib.Tactic.Ring

/-! Integration by parts for an entire momentum phase with a smooth inverse
differential. The derivatives land on the weight and its variable coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube

open Complex MeasureTheory Filter Set
open UniqueCFT.Modular.Bisognano (Flat partialAt Amplitude)
open scoped ContDiff Topology
open UniqueCFT.Modular.Bisognano (smooth_left_derivative)

variable {m : ℕ} {K : Set (Flat m)} {g : ℂ → Flat m → ℂ}

theorem Weight.derivative (h : Weight K g) (j : Fin m) :
    Weight K (fun z => partialAt j (g z)) := by
  refine ⟨h.compact,?_,fun z => ((h.slice z).partialDeriv j).support⟩
  have hd := smooth_left_derivative (F := fun x z => g z x)
    (h.smooth.comp (contDiff_snd.prodMk contDiff_fst))
  exact (hd.comp (contDiff_snd.prodMk contDiff_fst)).clm_apply contDiff_const

theorem Weight.divergence {b : Fin m → ℂ → Flat m → ℂ} (hk : IsCompact K)
    (h : ∀ j, Weight K (b j)) : Weight K (fun z x => -(∑ j, partialAt j (b j z) x)) := by
  refine ⟨hk,?_,fun z => closure_minimal ?_ hk.isClosed⟩
  · exact (ContDiff.sum (f := fun j (q : ℂ × Flat m) => partialAt j (b j q.1) q.2)
      fun j _ => ((h j).derivative j).smooth).neg
  intro x hx
  by_contra hn
  have he (j : Fin m) : partialAt j (b j z) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h' => hn (((h j).derivative j).support z h'))
  exact hx (by simp only [he,Finset.sum_const_zero,neg_zero])

namespace Phase

variable (P : Phase m)

private theorem parts (h : Weight K g) (z : ℂ) (p : Flat m) (j : Fin m) :
    (∫ x, partialAt j (P.plane z p) x * g z x) =
      -(∫ x, P.plane z p x * partialAt j (g z) x) := by
  have h₁ := P.plane_position z p
  have h₂ := h.slice z
  have hp := h₂.partialDeriv j
  refine neg_eq_iff_eq_neg.mp (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := P.plane z p) (g := g z) (v := Pi.single j 1)
    (((h₁.continuous_fderiv (by simp)).clm_apply continuous_const).mul h₂.smooth.continuous
      |>.integrable_of_hasCompactSupport h₂.hasCompactSupport.mul_left)
    ((h₁.continuous.mul hp.smooth.continuous).integrable_of_hasCompactSupport
      hp.hasCompactSupport.mul_left)
    ((h₁.continuous.mul h₂.smooth.continuous).integrable_of_hasCompactSupport
      h₂.hasCompactSupport.mul_left)
    (fun x _ => h₁.differentiable (by simp) x)
    (fun x _ => h₂.smooth.differentiable (by simp) x)).symm

/-- Every momentum coordinate can be absorbed into a new weight. -/
theorem coordinate (h : Weight K g) (i : Fin m) :
    ∃ q, Weight K q ∧ ∀ z p, (p i : ℂ) * P.transform K g z p = P.transform K q z p := by
  obtain ⟨B,hB,hi⟩ := P.inverse i
  let b (j : Fin m) (z : ℂ) (x : Flat m) := B j z x * g z x
  have hb (j) : Weight K (b j) := h.mul (hB j)
  have hq := Weight.divergence h.compact hb
  refine ⟨_,hq,fun z p => ?_⟩
  have hp := P.plane_position z p
  have h₁ (j : Fin m) : Integrable (fun x => partialAt j (P.plane z p) x * b j z x) := by
    have hj := (hb j).slice z
    exact (((hp.continuous_fderiv (by simp)).clm_apply continuous_const).mul hj.smooth.continuous
      |>.integrable_of_hasCompactSupport hj.hasCompactSupport.mul_left)
  have h₂ (j : Fin m) : Integrable (fun x => P.plane z p x * partialAt j (b j z) x) := by
    have hj := ((hb j).slice z).partialDeriv j
    exact (hp.continuous.mul hj.smooth.continuous).integrable_of_hasCompactSupport
      hj.hasCompactSupport.mul_left
  rw [P.transform_full h,P.transform_full hq,← integral_const_mul]
  calc
    _ = ∫ x, ∑ j, partialAt j (P.plane z p) x * b j z x := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [hi z p x,Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [P.plane_dx]
      unfold b
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => h₁ j)]
      simp_rw [P.parts (hb _) z p,mul_neg,Finset.mul_sum]
      rw [integral_neg,integral_finsetSum _ (fun j _ => h₂ j),Finset.sum_neg_distrib]

end Phase
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube
