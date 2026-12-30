module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Silent.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The covariance of an invariant potential with zero root gradient
decays faster than the sixth power of the distance, and its sum over all
translations is zero. The rate depends on the model only. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Critical Reference Meet.Reading Filter Finset
open Letter.Packet Letter.Packet.Field Letter.Packet.Field.Low
open Letter.Packet.Low (Leading table cut cut_spec screen balance region_pair region_norm boxes)
open Letter.Packet.Field.Plane (partialSum price price_nonneg pair rough left_tail right_tail lift
  lift_norm paired partial_norm)
open Meet.Restart.Layer (slice_summable slice_hasSum gradient region shiftMap_apply)
open LocalTest (regular)
open NonGaussian (betaChi)
open scoped RealInnerProductSpace Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A} {x : regular v.fixed}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

/-- A zero gradient hides the potential from all low energies. -/
theorem silent_of_gradient (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v) (hx : x ∈ v.U.Sym v.fixed)
    (hz : gradient v.homogeneous v.estimates 0 x = 0) : Silent v x :=
  ⟨hx,fun hd hw a => Letter.Packet.Low.reading_zero hν hS hp hQ he hd hw a hx hz⟩

theorem norm_price (x : regular v.fixed) (k : ℕ) : ‖x.val‖ ≤ price v x k := by
  rw [← (slice_hasSum v.fixed x).tsum_eq]
  refine tsum_of_norm_bounded (slice_summable v.fixed x k).hasSum fun n => ?_
  exact le_mul_of_one_le_left (norm_nonneg _) (Orbit.weight_one k n)

private theorem shift_power {a b α : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (h : a ≤ 32*b) (h₀ : 0 ≤ α)
    (hα : α ≤ 4) : b^(-(2*α)) ≤ 32^8 * a^(-(2*α)) := by
  have ha₀ : 0 < a := one_pos.trans_le ha
  rw [Real.rpow_neg hb.le,Real.rpow_neg ha₀.le,← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos ha₀ _),inv_mul_le_iff₀ (Real.rpow_pos_of_pos hb _)]
  refine (Real.rpow_le_rpow ha₀.le h (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num) hb.le,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hb.le _)
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show 2*α ≤ ((8:ℕ):ℝ) by push_cast; linarith only [hα])).trans_eq (Real.rpow_natCast _ _)

/-- The rate α and the constant do not depend on the potential. -/
theorem silent_pair (v : Model Q Δ m A) (he : Outer v) :
    ∃ α : ℝ, 3 < α ∧ α ≤ 4 ∧ ∃ C ≥ (0:ℝ), ∀ x : regular v.fixed, Silent v x →
      ∀ i : Site, |pair v x x i| ≤ C * price v x 8 ^ 2 * (1 + ‖i‖)^(-(2*α)) := by
  obtain ⟨α,hα,hα',C,hC,hr⟩ := silent_read v he
  refine ⟨α,hα,hα',(1+(C^2+2))*32^8,by positivity,fun x hx i => ?_⟩
  let P := price v x 8
  have hP : 0 ≤ P := price_nonneg v x 8
  have hn : ‖x.val‖ ≤ P := norm_price x 8
  have h₀ : 0 ≤ (1+‖i‖)^(-(2*α)) := Real.rpow_nonneg (by positivity) _
  have hi : 1 ≤ 1+‖i‖ := le_add_of_nonneg_right (norm_nonneg i)
  have hα₀ : 0 ≤ α := by linarith only [hα]
  by_cases h : 32 < 1+‖i‖
  · obtain ⟨h₁,h₂⟩ := cut_spec h
    let N := cut i
    have hN : (0:ℝ) < (N:ℝ)+1 := by positivity
    have hN₁ : (1:ℝ) ≤ (N:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
    let t := ((N:ℝ)+1)^(-(2*α))
    have ht : 0 ≤ t := Real.rpow_nonneg hN.le _
    have hs : t ≤ 32^8 * (1+‖i‖)^(-(2*α)) := shift_power hi hN h₂ hα₀ hα'
    obtain ⟨f,hf⟩ := table v x
    have e₁ : |pair v (partialSum v x N) (partialSum v x N) i| ≤ (C*P)^2*t := by
      rw [pair,shiftMap_apply,hf N]
      refine (paired v (f N) (f N) i h₁).trans ?_
      have h₃ := hr x hx N (f N) (hf N)
      refine (mul_self_le_mul_self (norm_nonneg _) h₃).trans_eq ?_
      change C*P*((N:ℝ)+1)^(-α)*(C*P*((N:ℝ)+1)^(-α)) = (C*P)^2*((N:ℝ)+1)^(-(2*α))
      rw [show -(2*α) = -α + -α by ring,Real.rpow_add hN]
      ring
    have e₂ : P/((N:ℝ)+1)^8 ≤ P*t := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hP
      unfold t
      rw [Real.rpow_neg hN.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hN _) ?_
      refine (Real.rpow_le_rpow_of_exponent_le hN₁
        (show 2*α ≤ ((8:ℕ):ℝ) by push_cast; linarith only [hα'])).trans_eq (Real.rpow_natCast _ _)
    have h₃ := left_tail v x x i N 8
    have h₄ := right_tail v (partialSum v x N) x i N 8
    have h₅ : P/((N:ℝ)+1)^8*‖x.val‖ ≤ P*t*P := mul_le_mul e₂ hn (norm_nonneg _) (by positivity)
    have h₆ : ‖(partialSum v x N).val‖*(P/((N:ℝ)+1)^8) ≤ P*(P*t) :=
      mul_le_mul ((partial_norm v x N).trans hn) e₂ (by positivity) hP
    have h₇ : |pair v x x i| ≤ (C^2+2)*P^2*t := by linarith only [h₃,h₄,h₅,h₆,e₁]
    refine h₇.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
    have h₈ : 0 ≤ P^2*32^8*(1+‖i‖)^(-(2*α)) := by positivity
    linarith only [h₈]
  · have h₁ := shift_power (a := 1+‖i‖) (b := 1) hi one_pos (by linarith only [not_lt.mp h]) hα₀ hα'
    rw [Real.one_rpow] at h₁
    have h₂ : |pair v x x i| ≤ P^2 := (rough v x x i).trans (by
      rw [sq]
      exact mul_self_le_mul_self (norm_nonneg _) hn)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ P^2 by positivity)
    have h₄ : 0 ≤ (C^2+2)*P^2*32^8*(1+‖i‖)^(-(2*α)) := by positivity
    linarith only [h₂,h₃,h₄]

/-- With zero gradient the covariances sum to zero. -/
theorem silent_sum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v) (hx : Silent v x)
    (hz : gradient v.homogeneous v.estimates 0 x = 0) : HasSum (pair v x x) 0 := by
  have hj := Letter.Packet.Field.Plane.Vertex.joint v.system hν hS hp hQ
  obtain ⟨α,hα,hα',D,hD,hd⟩ := silent_pair v he
  obtain ⟨β,hβ,_,C₀,hC₀,hr⟩ := silent_read v he
  obtain ⟨f,hf⟩ := table v x
  let C := C₀ * price v x 8
  have hC : 0 ≤ C := mul_nonneg hC₀ (price_nonneg v x 8)
  have hc (N : ℕ) : ‖(v.cylinder (f N)).read v.system‖ ≤ C / ((N:ℝ)+1)^3 := by
    refine (hr x hx N (f N) (hf N)).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [Real.rpow_neg (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    refine (Real.rpow_natCast _ 3).symm.trans_le (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left (Nat.cast_nonneg N)) ?_)
    push_cast
    exact hβ.le
  have hs : Summable (pair v x x) := summable_decay (by linarith only [hα] : (3:ℝ) < 2*α) (hd x hx)
  let T := ∑' i, |pair v x x i|
  have hT : 0 ≤ T := tsum_nonneg fun _ => abs_nonneg _
  let B := 512*C*Real.sqrt (8*T)
  have hl : Tendsto (fun M : ℕ => B/((M:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hg : Tendsto (fun M => ⟪screen (v := v) hj f M,
      lift v (region v.fixed v.homogeneous x M).val⟫) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M => ?_) hl
    have h₁ : ‖screen (v := v) hj f M‖ ≤ 512*C/((M:ℝ)+1)^3 := by
      rw [screen,LinearIsometry.norm_map]
      refine (hc (M/8)).trans ?_
      have hq : (M:ℝ)+1 ≤ 8*(((M/8:ℕ):ℝ)+1) := by
        exact_mod_cast (show M+1 ≤ 8*(M/8+1) by omega)
      have hw := pow_le_pow_left₀ (by positivity) hq 3
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_left hw hC).trans_eq ?_
      ring
    have h₂ : ‖(region v.fixed v.homogeneous x M).val‖ ≤ Real.sqrt (8*T) * ((M:ℝ)+1)^2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      refine (region_norm v x M).trans ?_
      refine (mul_le_mul_of_nonneg_left (hs.abs.sum_le_tsum _ fun _ _ => abs_nonneg _)
        (by positivity)).trans ?_
      have h₃ : ((M:ℝ)+1)^3 ≤ (((M:ℝ)+1)^2)^2 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg M)) (by norm_num)
      have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 8*T by positivity)
      linarith only [h₄]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul h₁ ((lift_norm v _).trans h₂)
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    unfold B
    field_simp
  have hh := (balance hj hz hf).add hg
  rw [add_zero] at hh
  have hk : Tendsto (fun M => ∑ i ∈ box M, pair v x x i) atTop (𝓝 0) := by
    refine hh.congr fun M => ?_
    rw [sub_add_cancel,region_pair]
  have ht := hs.hasSum
  rwa [tendsto_nhds_unique (ht.comp boxes) hk] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
