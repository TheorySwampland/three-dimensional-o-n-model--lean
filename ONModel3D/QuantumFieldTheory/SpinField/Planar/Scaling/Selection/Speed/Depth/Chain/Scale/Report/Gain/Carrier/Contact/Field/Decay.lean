module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Field.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Decay.Covariance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Decay.Covariance
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Covariances of the centred averaged reading and its translates by
whole cells. They decay faster than the inverse square of the distance,
with the square mean in the free box as the only size. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open Pinned (overlapOf overlapOf_neg split readingMap)
open Pinned.Slab (move)
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Displacement (evenGain)
open Stress.Fixed.Shell (mirror)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The rate and the constant do not depend on the cell width. -/
theorem centred_decay (hν : IsFreeBoundaryState betaChi ν) : ∃ ε : ℝ, 0 < ε ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ m : ℕ in atTop,
    ∀ e : Site, |∫ σ, centred ν m σ * centred ν m (StatisticalMechanics.shift (node (2*m+1) 0 e) σ) ∂ν.toMeasure| ≤
      A*height ν 2 m^2*(1+‖e‖)^(-(2+2*ε)) := by
  obtain ⟨ε,A₀,hε,hA₀,k,hk⟩ := evenGain hν Current.bounded_twist
  obtain ⟨C,hC,hprior⟩ := square_prior hν
  let K := max k 1
  let N₀ := 64*K+67
  let p := 2+2*ε
  have hp : 0 < p := by positivity
  refine ⟨ε,hε,C*(1+N₀:ℝ)^p + A₀^2*192^p,by positivity,?_⟩
  have ht : Tendsto (fun m : ℕ => 32*(2*m+1)) atTop atTop :=
    tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  filter_upwards [ht.eventually hk] with m hm e
  let s := 2*m+1
  let r := 32*s
  let X := signal ν m
  let H := height ν 2 m
  have hH : 0 ≤ H := lpNorm_nonneg
  have hs : (0:ℝ) < s := by positivity
  let a : Site := node s 0 e
  have ha (j : Fin 3) : a j = s*e j := by simp [a,node]
  have hX (σ : Ω) : X σ = centred ν m σ := signal_apply ν m σ
  have hsup := (supported_centred ν m).mono (Nat.mul_le_mul_right (2*m+1) (show 5 ≤ 32 by norm_num))
  have hreads : DependsOn X (box r : Set Site) := fun σ τ h => by rw [hX,hX]; exact hsup.depends h
  have he : (∫ σ, centred ν m σ * centred ν m (StatisticalMechanics.shift (node (2*m+1) 0 e) σ) ∂ν.toMeasure) =
      overlapOf ν X a := integral_congr_ae (.of_forall fun σ => by
    change _ = X σ * X (move a σ)
    rw [hX,hX]
    rfl)
  rw [he]
  have hw : 0 < (1+‖e‖)^(-p) := Real.rpow_pos_of_pos (by positivity) _
  let N := ⌊‖e‖⌋₊
  have hN : (N:ℝ) ≤ ‖e‖ := Nat.floor_le (norm_nonneg e)
  have hN' : ‖e‖ < N+1 := Nat.lt_floor_add_one _
  by_cases hlarge : N₀ ≤ N
  · have hj : ∃ j, (N:ℤ) ≤ |e j| := by
      by_contra! hh
      have h₁ : e ∈ box (N-1) := (Pressure.box_mem_iff _ _).mpr fun j => by
        have := abs_lt.mp (hh j)
        constructor <;> omega
      have h₂ := Critical.mem_box_norm.mp h₁
      have h₃ : ((N-1 : ℕ):ℝ)+1 = N := by exact_mod_cast (show N-1+1 = N by omega)
      linarith only [h₂,h₃,hN]
    obtain ⟨j,hj⟩ := hj
    have hpred : Stress.Fixed.prediction X r ≤ H := by
      have hb : IsBoundedObservable X := ⟨X.continuous.measurable,‖X‖,fun σ => X.norm_coe_le_norm σ⟩
      refine (Stress.Fixed.Construction.prediction_le_integral (by omega) hb.1
        (X.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).trans ?_
      have h₁ := height_mono ν one_le_two m
      have h₂ := height_power ν one_pos m
      simp only [pow_one] at h₂
      rw [h₂] at h₁
      refine (integral_congr_ae (.of_forall fun σ => ?_)).trans_le h₁
      rw [hX]
    have hmir (n : ℕ) (hn : K*r ≤ n) : mirror ν X n ≤ A₀*H*((r:ℝ)/n)^(1+ε) := by
      have hbox : Stress.Fixed.Construction.Displacement.InBox ν r X :=
        ⟨X.continuous.measurable,X.continuous.memLp_of_hasCompactSupport (.of_compactSpace _),hreads⟩
      have hz : (∫ σ, X σ ∂ν.toMeasure) = 0 := Pinned.centre_mean ν (readingMap m)
      refine (hm X hbox (signal_invariant ν m) hz n ((Nat.mul_le_mul_right r (le_max_left k 1)).trans hn)).trans ?_
      exact (mul_le_mul_of_nonneg_left hpred (by positivity)).trans_eq (by ring)
    have key (b : Site) (q : ℕ) (hb : b j = q) (hq : s*N ≤ q) : |overlapOf ν X b| ≤ A₀^2*H^2*(192^p*(1+‖e‖)^(-p)) := by
      let h := q/2
      have hsN : s*(64*K+67) ≤ s*N := Nat.mul_le_mul_left s hlarge
      have hh₁ : K*r ≤ h := by
        have : 2*(K*r) + 2 ≤ q := by
          have e₁ : 2*(K*r) = s*(64*K) := by simp only [r]; ring
          have e₂ : s*(64*K+67) = s*(64*K)+s*67 := by ring
          have : 1 ≤ s := by omega
          omega
        omega
      have hr : r ≤ h := (Nat.le_mul_of_pos_left r (by omega : 0 < K)).trans hh₁
      obtain ⟨h₁,h₂,h₃⟩ := split hν hreads (a := b) (q := q) (h := h) hb hr (by omega)
      have g₁ := (reflected_mirror hν m j (Or.inl rfl) h).trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hmir h hh₁) 2)
      have g₂ := (reflected_mirror hν m j (Or.inr rfl) (q-h)).trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hmir (q-h) (by omega)) 2)
      have hh₀ : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
      have g₃ : ((r:ℝ)/((q-h : ℕ):ℝ))^(1+ε) ≤ ((r:ℝ)/h)^(1+ε) :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (Nat.cast_nonneg r) hh₀
          (Nat.cast_le.mpr (by omega))) (by positivity)
      let y := ((r:ℝ)/h)^(1+ε)
      have hy : 0 ≤ y := by positivity
      have g₄ : overlapOf ν X b ^ 2 ≤ ((A₀*H*y)^2)*((A₀*H*y)^2) := by
        refine h₃.trans (mul_le_mul g₁ (g₂.trans ?_) h₂ (by positivity))
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left g₃ (by positivity)) 2
      have g₅ : |overlapOf ν X b| ≤ (A₀*H*y)^2 := by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        exact g₄.trans_eq (sq _).symm
      refine g₅.trans ?_
      have g₆ : y^2 ≤ 192^p*(1+‖e‖)^(-p) := by
        have e₁ : y^2 = ((r:ℝ)/h)^p := by
          simp only [y]
          rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
          congr 1
          simp only [p]
          push_cast
          ring
        rw [e₁,Real.rpow_neg (by positivity),← div_eq_mul_inv,← Real.div_rpow (by norm_num) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ hp.le
        rw [div_le_div_iff₀ hh₀ (by positivity)]
        have e₂ : (s:ℝ)*N ≤ 2*h+1 := by exact_mod_cast (show s*N ≤ 2*h+1 by omega)
        have e₃ : (r:ℝ) = 32*s := by simp only [r]; push_cast; ring
        have e₄ : (67:ℝ) ≤ N := by exact_mod_cast (show 67 ≤ N by omega)
        have e₅ : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
        rw [e₃]
        have e₆ : (s:ℝ)*(1+‖e‖) ≤ s*N + 2*s := by nlinarith only [hN',hs]
        nlinarith only [e₂,e₄,e₅,e₆]
      calc
        (A₀*H*y)^2 = A₀^2*H^2*y^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left g₆ (by positivity)
    have hfin : |overlapOf ν X a| ≤ A₀^2*H^2*(192^p*(1+‖e‖)^(-p)) := by
      rcases le_total 0 (e j) with h₀ | h₀
      · refine key a (s*(e j).toNat) ?_ (Nat.mul_le_mul_left s ?_)
        · rw [ha]
          push_cast
          rw [Int.toNat_of_nonneg h₀]
        · rw [abs_of_nonneg h₀] at hj
          omega
      · rw [← overlapOf_neg hν]
        refine key (-a) (s*(-e j).toNat) ?_ (Nat.mul_le_mul_left s ?_)
        · rw [Pi.neg_apply,ha]
          push_cast
          rw [Int.toNat_of_nonneg (by omega)]
          ring
        · rw [abs_of_nonpos h₀] at hj
          omega
    refine hfin.trans ?_
    change _ ≤ (C*(1+N₀:ℝ)^p + A₀^2*192^p)*H^2*(1+‖e‖)^(-p)
    have : 0 ≤ C*(1+N₀:ℝ)^p*H^2*(1+‖e‖)^(-p) := by positivity
    linarith only [this]
  · have h₁ : |overlapOf ν X a| ≤ C*H^2 := by
      refine le_trans ?_ (hprior m)
      have hp' := (Threshold.state_of_free hν).stationary a
      have hc : Continuous fun σ => X σ^2 := X.continuous.pow 2
      have hst : (∫ σ, X (move a σ)^2 ∂ν.toMeasure) = ∫ σ, X σ^2 ∂ν.toMeasure := by
        have h := integral_map hp'.aemeasurable hc.aestronglyMeasurable (μ := ν.toMeasure)
        rw [hp'.map_eq] at h
        exact h.symm
      have hi (Z : C(Ω,ℝ)) : Integrable Z ν.toMeasure :=
        Z.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have i₁ := hi (X^2)
      have i₂ := hi ((X.comp (move a))^2)
      have h₂ : (∫ σ, (1/2*X σ^2 + 1/2*X (move a σ)^2) ∂ν.toMeasure) = ∫ σ, X σ^2 ∂ν.toMeasure := by
        refine (integral_add (i₁.const_mul (1/2)) (i₂.const_mul (1/2))).trans ?_
        change (∫ σ, 1/2*X σ^2 ∂ν.toMeasure) + (∫ σ, 1/2*X (move a σ)^2 ∂ν.toMeasure) = _
        rw [integral_const_mul,integral_const_mul,hst]
        ring
      have h₃ : |overlapOf ν X a| ≤ ∫ σ, (1/2*X σ^2 + 1/2*X (move a σ)^2) ∂ν.toMeasure := by
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun σ => abs_nonneg _)
          ((i₁.const_mul (1/2)).add (i₂.const_mul (1/2))) (.of_forall fun σ => ?_))
        change |X σ * X (move a σ)| ≤ 1/2*X σ^2 + 1/2*X (move a σ)^2
        rw [abs_le]
        constructor <;> nlinarith only [sq_nonneg (X σ + X (move a σ)),sq_nonneg (X σ - X (move a σ))]
      refine (h₃.trans_eq h₂).trans_eq (integral_congr_ae (.of_forall fun σ => ?_))
      change X σ^2 = |centred ν m σ|^2
      rw [hX,sq_abs]
    have h₂ : 1 ≤ (1+N₀:ℝ)^p*(1+‖e‖)^(-p) := by
      rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos (by positivity) _)]
      refine Real.rpow_le_rpow (by positivity) ?_ hp.le
      have : (N:ℝ)+1 ≤ N₀ := by exact_mod_cast (show N+1 ≤ N₀ by omega)
      linarith only [hN',this]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C*H^2 by positivity)
    have h₄ : 0 ≤ A₀^2*192^p*H^2*(1+‖e‖)^(-p) := by positivity
    change _ ≤ (C*(1+N₀:ℝ)^p + A₀^2*192^p)*H^2*(1+‖e‖)^(-p)
    linarith only [h₁,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
