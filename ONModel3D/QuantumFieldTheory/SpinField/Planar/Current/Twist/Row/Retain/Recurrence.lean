module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Full
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Result

/-! The loss from a fixed number of earlier cuts is integrated once.
It is then absorbed uniformly at all depths of one long interval.
This argument also works for zero or infinite incoming mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage

open Filter MeasureTheory NonGaussian Budget Height Bridge Threshold
open Long (markCost powers profile rootMass rootMass_pos rootMass_lower delay)
open Long.Stage (envelope Closes)
open Long.Margin (bulk bulk_pos)
open Long.Cone.State (collect)
open Bridge.Prediction (region)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v m k j ℓ M : ℕ}
    {d A C ξ ε τ ρ β θ : ℝ}
    {I E Ω : Type} [MeasurableSpace Ω] [Fintype I] [Fintype E] [DecidableEq I]
    {z : Stage I E Ω} {P : ℕ → z.Reading}

def allowance (A d θ C : ℝ) (k : ℕ) := θ * (A/d/(2:ℝ)^((k:ℝ)+C/2))

def slice (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (ξ : ℝ) (m : ℕ) :=
  (2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m

theorem slice_pos (hν : IsFreeBoundaryState betaChi ν) (v : ℕ) (ξ : ℝ) (m : ℕ) :
    0 < slice ν v ξ m :=
  mul_pos (by positivity) (rootMass_pos (boxSum_pos hν) v m)

theorem absorb (hν : IsFreeBoundaryState betaChi ν) (hg : Growth (dyadicLog (boxSum ν)) C)
    (hξ : 0 ≤ ξ) (hA : 0 < A) (hd : 0 < d) (hθ : 0 < θ) (hm : m ≤ k) (hkv : k ≤ v)
    (r : ℝ≥0∞) :
    ENNReal.ofReal (A * slice ν v ξ m / d) * r +
      ENNReal.ofReal (1/(θ * bulk ν v)) * (ENNReal.ofReal (allowance A d θ C k * bulk ν v) * r) ≤
      ENNReal.ofReal (2*A/d * slice ν v ξ m) * r := by
  let t := (2:ℝ)^((k:ℝ)+C/2)
  let W := slice ν v ξ m
  have ht : 0 < t := by unfold t; positivity
  have hroot := rootMass_pos (boxSum_pos hν) v m
  have hW : 0 < W := slice_pos hν ..
  have hbulk := bulk_pos hν v
  have hsmall : A/d/t ≤ A*W/d := by
    have h₁ := rootMass_lower (boxSum_pos hν) hg (hm.trans hkv)
    have h₂ : (2:ℝ)^((m:ℝ)+C/2) ≤ t := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by have : (m:ℝ) ≤ k := by exact_mod_cast hm
          linarith)
    have h₃ : 1 ≤ t * rootMass (boxSum ν) v m := h₁.trans (mul_le_mul_of_nonneg_right h₂ hroot.le)
    have h₄ : rootMass (boxSum ν) v m ≤ W := le_mul_of_one_le_left hroot.le
      (Real.one_le_rpow (by norm_num) (by positivity))
    have h₅ := h₃.trans (mul_le_mul_of_nonneg_left h₄ ht.le)
    rw [div_div,div_le_div_iff₀ (by positivity) hd]
    have h₆ := mul_le_mul_of_nonneg_left h₅ (mul_pos hA hd).le
    linarith only [h₆]
  change ENNReal.ofReal (A*W/d) * r + ENNReal.ofReal (1/(θ*bulk ν v)) *
    (ENNReal.ofReal (θ*(A/d/t)*bulk ν v) * r) ≤ _
  rw [collect (by positivity) (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have he : 1/(θ*bulk ν v) * (θ*(A/d/t)*bulk ν v) = A/d/t := by field_simp
  rw [he]
  refine (add_le_add le_rfl hsmall).trans_eq ?_
  change A*W/d + A*W/d = 2*A/d*W
  ring

def tail (P : ℕ → z.Reading) (ℓ j : ℕ) : z.Reading :=
  fun x e q => powers (fun i => P i x e q) 4 ℓ j

theorem mix_tail (hp : ∀ j, z.Known (P j)) (ℓ j : ℕ) :
    z.mix (tail P ℓ j) = powers (fun i => z.mix (P i)) 4 ℓ j := by
  let F (i : ℕ) : z.Reading := fun x e q =>
    ENNReal.ofReal ((2:ℝ)^(-(i:ℝ))) * P (j-i-4) x e q
  have hf (i) : z.Known (F i) := fun x e => (hp (j-i-4) x e).const_mul _
  exact (mix_fin hf (Finset.Ico ℓ (j+1))).trans
    (Finset.sum_congr rfl fun _ _ => mix_scale (hp _) _)

theorem mix_bound (hz : z.Valid) (hs : z.Separated M)
    (hp : ∀ j, z.Known (P j))
    (u w b : ℝ≥0∞) (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (h : ∀ x ∈ z.ends, ∀ (e : z.Ticket x) q, z.Fresh x q →
      z.loc e.val.2 ∉ region (z.loc x) (M*2^z.s.v) →
      P j x e q ≤ u * z.startRow x e q + w * z.lossRow ν ρ x e q + b * tail P ℓ j x e q) :
    z.mix (P j) ≤ u * z.incoming + w * z.mix (z.lossRow ν ρ) +
      b * powers (fun i => z.mix (P i)) 4 ℓ j := by
  have h₁ : z.Known (fun x e q => u * z.startRow x e q) :=
    fun x e => (z.known_start x e).const_mul _
  have h₂ : z.Known (fun x e q => w * z.lossRow ν ρ x e q) :=
    fun x e => (z.known_loss ν ρ x e).const_mul _
  have h₃ : z.Known (tail P ℓ j) := fun x e =>
    Finset.measurable_sum (Finset.Ico ℓ (j+1)) fun i _ =>
      (hp (j-i-4) x e).const_mul (ENNReal.ofReal ((2:ℝ)^(-(i:ℝ))))
  have h₄ : z.Known (fun x e q => u * z.startRow x e q + w * z.lossRow ν ρ x e q) :=
    fun x e => (h₁ x e).add (h₂ x e)
  rw [hz.incoming_eq,← mix_tail hp,← mix_scale h₃,← mix_scale (z.known_loss ν ρ),
    ← mix_scale z.known_start,← mix_add h₁,← mix_add h₄]
  exact mix_outside hz hs h

theorem finish (hz : z.Valid) (hs : z.Separated M)
    (hν : IsFreeBoundaryState betaChi ν) (hg : Growth (dyadicLog (boxSum ν)) C)
    (hξ : 0 ≤ ξ) (hA : 0 < A) (hd : 0 < d) (hθ : 0 < θ)
    (hr : z.rate = 1-τ/2) (hl : z.s.u + k = z.s.v)
    (hclose : Closes (boxSum ν) (envelope (2*A/d) d C) β ξ ε τ k)
    (hloss : z.mix (z.lossRow ν ρ) ≤ ENNReal.ofReal (allowance A d θ C k * bulk ν z.s.v) * z.incoming)
    (hp : ∀ j, z.Known (P j)) (hend : z.mix z.passRow ≤ z.mix (P k))
    (hc : ∀ i, z.mix (P i) ≤ ENNReal.ofReal (1/d) * z.incoming)
    (hf : ∀ i ≤ k, delay ξ k + 3 < i → ∀ x ∈ z.ends, ∀ (e : z.Ticket x) q, z.Fresh x q →
      z.loc e.val.2 ∉ region (z.loc x) (M*2^z.s.v) →
      P i x e q ≤
        ENNReal.ofReal (A * slice ν z.s.v ξ (i-delay ξ k) / d) * z.startRow x e q +
        ENNReal.ofReal (1/(θ * bulk ν z.s.v)) * z.lossRow ν ρ x e q +
        ENNReal.ofReal (markCost β ε k) * tail P (delay ξ k) i x e q) :
    z.outgoing ≤ ENNReal.ofReal (Long.cost ν τ k z.s) * z.incoming := by
  have hkv : k ≤ z.s.v := by omega
  have ho := hz.outgoing_le.trans (add_le_add le_rfl hend)
  rw [hr,reserve_of_length hl] at ho
  rw [Long.cost_eq _ _ hl]
  refine hclose (P := fun i => z.mix (P i)) hkv ?_ ho
  intro i hi
  have hiv := hi.trans hkv
  have hX := boxSum_pos hν
  have hh := (Long.profile_pos hX z.s.v ξ (delay ξ k) i).le
  by_cases he : i ≤ delay ξ k + 3
  · refine (hc i).trans (le_trans ?_ le_self_add)
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hb := mul_le_mul_of_nonneg_left (Long.small_le_profile hX hg hξ hiv he) (one_div_pos.mpr hd).le
    rw [mul_one,← mul_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)
  have hstep := mix_bound (j := i) (ℓ := delay ξ k) hz hs hp _ _ _ ν ρ (hf i hi (by omega))
  refine hstep.trans (add_le_add ((add_le_add le_rfl (mul_le_mul_right hloss _)).trans ?_) le_rfl)
  refine (absorb hν hg hξ hA hd hθ ((Nat.sub_le _ _).trans hi) hkv _).trans ?_
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hb := mul_le_mul_of_nonneg_left
    (Long.cone_le_profile hX hg hξ (show delay ξ k ≤ i by omega) hiv) (show 0 ≤ 2*A/d by positivity)
  rw [← mul_assoc (2*A/d) ((2:ℝ)^(C/2))] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage
end
