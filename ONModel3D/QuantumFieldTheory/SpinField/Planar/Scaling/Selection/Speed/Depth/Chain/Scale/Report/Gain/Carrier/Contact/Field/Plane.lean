module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Field.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cut.Frame
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Plane
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Field.Cesaro
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sums of the covariances of the centred reading over a plane of cells.
Lateral averages are almost positive under every shift in time, and the
covariances have a common summable bound. So after division by the
square of a diverging size the limits have nonnegative plane sums. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory StatisticalMechanics NonGaussian
open Pinned (overlapOf readingMap flat flat_apply lateral window sideways site site_time site_first site_second forall_axis)
open Pinned.Slab (move size move_move)
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (along)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The covariance of the centred reading and its translate by cells. -/
@[expose] def lag (ν : ProbabilityMeasure Ω) (m : ℕ) (e : Site) : ℝ :=
  ∫ σ, centred ν m σ * centred ν m (StatisticalMechanics.shift (node (2*m+1) 0 e) σ) ∂ν.toMeasure

theorem lag_overlap (ν : ProbabilityMeasure Ω) (m : ℕ) (e : Site) :
    lag ν m e = overlapOf ν (signal ν m) (node (2*m+1) 0 e) :=
  integral_congr_ae (.of_forall fun σ => by
    change _ = signal ν m σ * signal ν m (move (node (2*m+1) 0 e) σ)
    rw [signal_apply,signal_apply]
    rfl)

private theorem node_site (t : Fin 3) (s : ℕ) (k : ℤ) (z : ℤ × ℤ) :
    node s 0 (site t k z.1 z.2) = sideways t s z + along t (s*k) := by
  refine funext ((forall_axis t).mpr ⟨?_,?_,?_⟩) <;> fin_cases t <;>
    simp [node,site,sideways,along]

/-- Pairings of the lateral average in terms of the covariances. -/
private theorem flat_pair (hν : IsFreeBoundaryState betaChi ν) (t : Fin 3) (m n : ℕ) (k : ℤ) :
    (∫ σ, flat ν t (2*m+1) n (readingMap m) σ *
      flat ν t (2*m+1) n (readingMap m) (move (along t ((2*m+1 : ℕ)*k)) σ) ∂ν.toMeasure) =
        ((2*n+1:ℝ)^2)⁻¹ * ∑ p ∈ window n, ∑ q ∈ window n, lag ν m (site t k (q-p).1 (q-p).2) := by
  let s := 2*m+1
  let X := signal ν m
  let b := along t ((s:ℕ)*k)
  have hf (σ : Ω) : flat ν t s n (readingMap m) σ = (2*n+1:ℝ)⁻¹ * ∑ p ∈ window n, X (move (sideways t s p) σ) := by
    rw [flat_apply]
    change ((2*n+1:ℝ)⁻¹ • ∑ p ∈ window n, X.comp (move (sideways t s p))) σ = _
    rw [ContinuousMap.smul_apply,ContinuousMap.sum_apply]
    rfl
  have hp (p q : ℤ × ℤ) : (∫ σ, X (move (sideways t s p) σ) * X (move (sideways t s q) (move b σ)) ∂ν.toMeasure) =
      lag ν m (site t k (q-p).1 (q-p).2) := by
    rw [lag_overlap,node_site]
    have hs := (Threshold.state_of_free hν).stationary (sideways t s p)
    let Z : C(Ω,ℝ) := X * X.comp (move (sideways t s (q-p) + b))
    have h₁ := integral_map hs.aemeasurable Z.continuous.aestronglyMeasurable (μ := ν.toMeasure)
    rw [hs.map_eq] at h₁
    refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h₁.symm
    change X (move (sideways t s p) σ) * X (move (sideways t s q) (move b σ)) =
      X (move (sideways t s p) σ) * X (move (sideways t s (q-p) + b) (move (sideways t s p) σ))
    rw [move_move,move_move]
    refine congrArg (fun a => X (move (sideways t s p) σ) * X (move a σ)) ?_
    rw [← Pinned.sideways_sub]
    abel
  have hi (p q : ℤ × ℤ) : Integrable (fun σ => X (move (sideways t s p) σ) *
      X (move (sideways t s q) (move b σ))) ν.toMeasure :=
    ((X.comp (move (sideways t s p))) * ((X.comp (move (sideways t s q))).comp (move b))).continuous
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : Ω) : flat ν t s n (readingMap m) σ * flat ν t s n (readingMap m) (move b σ) =
      ((2*n+1:ℝ)^2)⁻¹ * ∑ p ∈ window n, ∑ q ∈ window n, X (move (sideways t s p) σ) *
        X (move (sideways t s q) (move b σ)) := by
    rw [hf,hf,← sum_mul_sum,sq,mul_inv]
    ring
  change (∫ σ, flat ν t s n (readingMap m) σ * flat ν t s n (readingMap m) (move b σ) ∂ν.toMeasure) = _
  simp only [he]
  rw [integral_const_mul,integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hi p q]
  refine congrArg _ (sum_congr rfl fun p _ => ?_)
  rw [integral_finsetSum _ fun q _ => hi p q]
  exact sum_congr rfl fun q _ => hp p q

/-- A common summable bound on each plane. -/
private theorem summable_site {p : ℝ} (hp : 2 < p) (t : Fin 3) (k : ℤ) :
    Summable fun z : ℤ × ℤ => (1+‖site t k z.1 z.2‖)^(-p) := by
  have h := summable_line (r := p/2) (by linarith only [hp])
  have h₀ (n : ℤ) : 0 ≤ (1+|(n:ℝ)|)^(-(p/2)) := Real.rpow_nonneg (by positivity) _
  refine Summable.of_nonneg_of_le (fun z => Real.rpow_nonneg (by positivity) _) (fun z => ?_)
    (h.mul_of_nonneg h h₀ h₀)
  have hj (j : Fin 3) : (1+‖site t k z.1 z.2‖)^(-(p/2)) ≤ (1+|(site t k z.1 z.2 j:ℝ)|)^(-(p/2)) := by
    have h₂ := norm_le_pi_norm (site t k z.1 z.2) j
    rw [Int.norm_eq_abs] at h₂
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [h₂]) (by linarith only [hp])
  have h₁ := hj (t+1)
  have h₂ := hj (t+2)
  rw [site_first] at h₁
  rw [site_second] at h₂
  rw [show -p = -(p/2) + -(p/2) by ring,Real.rpow_add (by positivity)]
  exact mul_le_mul h₁ h₂ (Real.rpow_nonneg (by positivity) _) (h₀ _)

private def chart (t : Fin 3) (k : ℤ) : ℤ × ℤ ≃ ↥(plane t k) where
  toFun z := ⟨site t k z.1 z.2,site_time ..⟩
  invFun e := (e.val (t+1),e.val (t+2))
  left_inv _ := Prod.ext (site_first ..) (site_second ..)
  right_inv e := Subtype.ext (funext ((forall_axis t).mpr ⟨(site_time ..).trans e.property.symm,
    site_first ..,site_second ..⟩))

/-- The lower bound for one cell width. -/
private theorem plane_lower (hν : IsFreeBoundaryState betaChi ν) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (t : Fin 3) (k : ℤ), (∀ k, Summable fun z : ℤ × ℤ => lag ν m (site t k z.1 z.2)) →
      -(B*(1+Real.sqrt (∑' z : ℤ × ℤ, lag ν m (site t 0 z.1 z.2)))) ≤ ∑' z : ℤ × ℤ, lag ν m (site t k z.1 z.2) := by
  obtain ⟨B,hB,h⟩ := Pinned.slab_lower hν
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with m hm t k hs
  have h₁ := cesaro (hs k)
  have h₂ := cesaro (hs 0)
  have h₃ := (((Real.continuous_sqrt.tendsto _).comp h₂).const_add 1).const_mul B |>.neg
  refine le_of_tendsto_of_tendsto h₃ h₁ ?_
  filter_upwards [hm t] with n hn
  have h₄ := hn ((2*m+1 : ℕ)*k)
  rw [flat_pair hν] at h₄
  refine le_trans (le_of_eq ?_) h₄
  have h₅ := flat_pair hν t m n 0
  have h₆ : size ν (flat ν t (2*m+1) n (readingMap m)) = Real.sqrt (((2*n+1:ℝ)^2)⁻¹ *
      ∑ p ∈ window n, ∑ q ∈ window n, lag ν m (site t 0 (q-p).1 (q-p).2)) := by
    rw [size,← h₅]
    refine congrArg Real.sqrt (integral_congr_ae (.of_forall fun σ => ?_))
    have hz : move (along t ((2*m+1 : ℕ)*0)) σ = σ := by
      funext x
      refine congrArg σ ?_
      simp [along]
    change _ = _ * _
    rw [hz]
    exact sq _
  rw [h₆]
  rfl

/-- Limits of the normalized covariances have nonnegative plane sums. -/
theorem plane_limit (hν : IsFreeBoundaryState betaChi ν) {ι : Type*} {l : Filter ι} [l.NeBot] {m : ι → ℕ}
    (hm : Tendsto m l atTop) {D : ι → ℝ} (hD : Tendsto D l atTop) {K : ℝ}
    (hK : ∀ᶠ i in l, height ν 2 (m i) ≤ K*D i) {C : Site → ℝ}
    (hC : ∀ e, Tendsto (fun i => (D i^2)⁻¹*lag ν (m i) e) l (𝓝 (C e))) (t : Fin 3) (k : ℤ) :
    0 ≤ ∑' e : ↥(plane t k), C e.val := by
  obtain ⟨ε,hε,A,hA,hdecay⟩ := centred_decay hν
  obtain ⟨B,hB,hlow⟩ := plane_lower hν
  let p := 2+2*ε
  have hp : 2 < p := by simp only [p]; linarith only [hε]
  have hw (k : ℤ) := summable_site hp t k
  have hbound : ∀ᶠ i in l, ∀ e, |(D i^2)⁻¹*lag ν (m i) e| ≤ A*K^2*(1+‖e‖)^(-p) := by
    filter_upwards [hm.eventually hdecay,hK,hD.eventually_gt_atTop 0] with i hi hk hd e
    have h₀ : 0 ≤ (1+‖e‖)^(-p) := Real.rpow_nonneg (by positivity) _
    have h₁ : height ν 2 (m i)^2 ≤ K^2*D i^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ lpNorm_nonneg hk 2
    rw [abs_mul,abs_of_pos (by positivity : 0 < (D i^2)⁻¹),inv_mul_le_iff₀ (by positivity)]
    refine (hi e).trans ?_
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hA) h₀
    exact h₂.trans_eq (by ring)
  have hsum (k : ℤ) : Tendsto (fun i => ∑' z : ℤ × ℤ, (D i^2)⁻¹*lag ν (m i) (site t k z.1 z.2)) l
      (𝓝 (∑' z : ℤ × ℤ, C (site t k z.1 z.2))) :=
    tendsto_tsum_of_dominated_convergence ((hw k).mul_left (A*K^2)) (fun z => hC _)
      (hbound.mono fun i hi z => hi _)
  have he : ∑' e : ↥(plane t k), C e.val = ∑' z : ℤ × ℤ, C (site t k z.1 z.2) :=
    ((chart t k).tsum_eq fun e => C e.val).symm
  rw [he]
  have hl : Tendsto (fun i => -(B*(D i^2)⁻¹) - B*(D i)⁻¹*Real.sqrt (∑' z : ℤ × ℤ,
      (D i^2)⁻¹*lag ν (m i) (site t 0 z.1 z.2))) l (𝓝 0) := by
    have h₁ := tendsto_inv_atTop_zero.comp hD
    have h₂ := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hD)
    have h₃ := ((h₂.const_mul B).neg).sub ((h₁.const_mul B).mul ((Real.continuous_sqrt.tendsto _).comp (hsum 0)))
    simpa using h₃
  refine le_of_tendsto_of_tendsto hl (hsum k) ?_
  filter_upwards [hm.eventually hlow,hbound,hD.eventually_gt_atTop 0] with i hi hb hd
  have hinv : 0 < (D i^2)⁻¹ := by positivity
  have hs (k : ℤ) : Summable fun z : ℤ × ℤ => lag ν (m i) (site t k z.1 z.2) := by
    have h₁ : Summable fun z : ℤ × ℤ => (D i^2)⁻¹*lag ν (m i) (site t k z.1 z.2) :=
      Summable.of_norm_bounded ((hw k).mul_left (A*K^2)) fun z => hb _
    exact (summable_mul_left_iff hinv.ne').mp h₁
  have h₁ := mul_le_mul_of_nonneg_left (hi t k hs) hinv.le
  rw [tsum_mul_left,tsum_mul_left]
  refine le_trans (le_of_eq ?_) h₁
  have h₂ : Real.sqrt ((D i^2)⁻¹*∑' z : ℤ × ℤ, lag ν (m i) (site t 0 z.1 z.2)) =
      (D i)⁻¹*Real.sqrt (∑' z : ℤ × ℤ, lag ν (m i) (site t 0 z.1 z.2)) := by
    rw [Real.sqrt_mul hinv.le,Real.sqrt_inv,Real.sqrt_sq hd.le]
  rw [h₂,← inv_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
