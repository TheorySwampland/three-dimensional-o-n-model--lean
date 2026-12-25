module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Ward
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flip

/-! The reflection of one coordinate at every site. Coordinates which do not see the
field have mean zero, so the covariances of item 1 in
research/critical-state/work/moderate.md, section 1, are bounded by the two-point
function along the empty axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open LayerBridge.Capacity (exchange mean_neg)
open Large.Sign (flip flip_other flip_hidden flip_eq integral_flip unit)
open Large.Plane (place)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {I E : Type} {N : ℕ+} {a b k : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g : I → ℝ} {U H : (I → Spin N) → ℝ}

/-- Reflect the coordinate `k` of every spin. -/
def mirror (k : Fin N) (σ : I → Spin N) : I → Spin N := flip k (fun _ => -1) σ

theorem mirror_self (σ : I → Spin N) (i : I) : (mirror k σ i).val k = -(σ i).val k := by
  simp [mirror, unit]

theorem mirror_other (σ : I → Spin N) (i : I) {l : Fin N} (hl : l ≠ k) :
    (mirror k σ i).val l = (σ i).val l := flip_other _ _ _ hl

theorem mirror_sq (σ : I → Spin N) (i : I) (l : Fin N) :
    (mirror k σ i).val l ^ 2 = (σ i).val l ^ 2 := by
  by_cases hl : l = k
  · rw [hl, mirror_self, neg_sq]
  · rw [mirror_other σ i hl]

theorem inner_mirror (σ : I → Spin N) (i j : I) :
    ⟪(mirror k σ i).val, (mirror k σ j).val⟫_ℝ = ⟪(σ i).val, (σ j).val⟫_ℝ := by
  simp only [mirror, flip_eq]
  exact (Large.Sign.isometry k (-1)).inner_map_map _ _

theorem exchange_mirror [Fintype E] (u v : E → I) (J : E → ℝ) (σ : I → Spin N) :
    exchange u v J (mirror k σ) = exchange u v J σ := by
  simp only [exchange, inner_mirror]

variable [Fintype I]

theorem mean_mirror (hH : ∀ σ, H (mirror k σ) = H σ) (F : (I → Spin N) → ℝ) :
    mean H (fun σ => F (mirror k σ)) = mean H F := by
  refine congrArg (· / partition H) ?_
  rw [← integral_flip (a := k) (fun _ : I => -1) fun σ => F σ * Real.exp (H σ)]
  exact integral_congr_ae (ae_of_all _ fun σ => by
    dsimp only
    rw [← hH σ]
    rfl)

theorem mean_reflected (hH : ∀ σ, H (mirror k σ) = H σ) (i : I) :
    mean H (fun σ => (σ i).val k) = 0 := by
  have h := mean_mirror hH fun σ => (σ i).val k
  simp only [mirror_self] at h
  rw [mean_neg] at h
  linarith only [h]

theorem mean_reflected_sum (hc : Continuous H) (hH : ∀ σ, H (mirror k σ) = H σ) (f : I → ℝ) :
    mean H (projection f k) = 0 := by
  have h := mean_sum hc (F := fun i σ => f i * (σ i).val k) Finset.univ fun i _ =>
    continuous_const.mul (continuous_coord i k)
  simp only [LayerBridge.Capacity.mean_const_mul, mean_reflected hH, mul_zero,
    Finset.sum_const_zero] at h
  exact h

theorem covariance_reflected (hc : Continuous H) (hH : ∀ σ, H (mirror k σ) = H σ) (f g : I → ℝ) :
    covariance H (projection f k) (projection g k) =
      mean H fun σ => projection f k σ * projection g k σ := by
  rw [covariance, mean_reflected_sum hc hH, zero_mul, sub_zero]

/-- The actions of the class do not see the sign along the empty axis. -/
theorem Easy.mirror [Fintype E] (h : Easy hab J g U) (u v : E → I) (σ : I → Spin N) :
    Large.Plane.energy a u v J g U (mirror b σ) = Large.Plane.energy a u v J g U σ := by
  have hp : U (Compare.mirror b σ) = U σ := by
    rw [← h.visible (Compare.mirror b σ) 1, ← h.visible σ 1]
    refine congrArg U (funext fun i => ?_)
    have hs : spinProj a b (Compare.mirror b σ i) = spinProj a b (σ i) :=
      Subtype.ext (PiLp.ext fun l => mirror_other σ i l.2.2)
    rw [place, place, hs]
  have hf : projection g a (Compare.mirror b σ) = projection g a σ := by
    simp only [projection, mirror_other σ _ hab]
  rw [Large.Plane.energy, exchange_mirror, hp, hf, Large.Plane.energy]

variable [Fintype E]

/-- Item 1: covariances in any two directions which see the field. -/
theorem Easy.covariance_direction_le (h : Easy hab J g U) (u v : E → I) {f f' : I → ℝ}
    {d e : Fin N → ℝ} (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, 0 ≤ f' i)
    (hd : ∑ j ∈ Finset.univ.erase b, d j ^ 2 ≤ 1) (he : ∑ j ∈ Finset.univ.erase b, e j ^ 2 ≤ 1) :
    |covariance (Large.Plane.energy a u v J g U)
        (fun σ => ∑ j ∈ Finset.univ.erase b, d j * projection f j σ)
        (fun σ => ∑ j ∈ Finset.univ.erase b, e j * projection f' j σ)| ≤
      mean (Large.Plane.energy a u v J g U) fun σ => projection f b σ * projection f' b σ :=
  (Compare.covariance_direction_le (h.admits u v) hf hf' hd he).trans_eq
    (covariance_reflected (h.continuous_energy u v) (h.mirror u v) f f')

/-- Item 1 for one coordinate. -/
theorem Easy.covariance_coord_le (h : Easy hab J g U) (u v : E → I) {f f' : I → ℝ} {c : Fin N}
    (hc : c ≠ b) (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, 0 ≤ f' i) :
    |covariance (Large.Plane.energy a u v J g U) (projection f c) (projection f' c)| ≤
      mean (Large.Plane.energy a u v J g U) fun σ => projection f b σ * projection f' b σ :=
  ((h.admits u v).abs_covariance_le hc.symm hf hf').trans_eq
    (covariance_reflected (h.continuous_energy u v) (h.mirror u v) f f')

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
