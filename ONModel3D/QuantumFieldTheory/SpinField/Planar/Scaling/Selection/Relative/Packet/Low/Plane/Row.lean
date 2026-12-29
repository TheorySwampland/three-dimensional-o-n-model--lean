module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Iteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum an arbitrary inverse power over parallel planes. Each plane
gains two powers, and a positive limiting coefficient gives the
matching lower bound on the opposite half of a strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Filter Finset
open QFTInfra.Foundation (Point radius)
open Letter.Packet.Field.Plane (Tangent site siteEquiv site_norm plane_sum line_sum negative
  negative_mem support weight_nonneg weight_lower)
open Letter.Packet.Field.Plane.Vertex (spot height lower_distance upper_distance)
open scoped Topology

theorem layer_low {p : ℝ} (hp : 2 < p) {C : ℝ} (hc : 0 ≤ C) :
    ∃ B ≥ (0:ℝ), ∀ t : ℕ, 1 ≤ t → ∀ j : ℤ, j ≤ 0 → ∀ f : Tangent → ℝ,
      (∀ y, |f y| ≤ C * radius (spot t j y)^(-p)) →
      Summable f ∧ |∑' y, f y| ≤ B * (t:ℝ)^(2-p) := by
  obtain ⟨D,hD,h⟩ := plane_sum hp
  refine ⟨C * 2^p * D,by positivity,fun t ht j hj f hf => ?_⟩
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht₀ := zero_lt_one.trans_le ht'
  obtain ⟨hs,hb⟩ := h t ht'
  have hm (y : Tangent) : ‖f y‖ ≤ C * 2^p * ((t:ℝ)+‖y‖)^(-p) := by
    have hq : 0 < (t:ℝ)+‖y‖ := by positivity
    have he : ((t:ℝ) + ‖y‖)/2 ≤ radius (spot t j y) := by
      linarith only [lower_distance t hj y,norm_nonneg j]
    have hw := Real.rpow_le_rpow_of_nonpos (half_pos hq) he (show -p ≤ 0 by linarith only [hp])
    rw [Real.div_rpow hq.le zero_le_two,div_eq_mul_inv,← Real.rpow_neg zero_le_two,neg_neg] at hw
    rw [Real.norm_eq_abs]
    refine ((hf y).trans (mul_le_mul_of_nonneg_left hw hc)).trans_eq ?_
    ring
  have hg := hs.mul_left (C * 2^p)
  have hsum := hg.of_norm_bounded hm
  refine ⟨hsum,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ((hsum.norm.tsum_le_tsum hm hg).trans ?_)
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

theorem below_low {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) :
    ∃ K > (0:ℝ), ∀ t : ℕ, 1 ≤ t → ∀ L : ℕ, 4*t ≤ L → ∀ f : ℤ → Tangent → ℝ,
      (∀ m ≤ 0, Summable (f m)) →
      (∀ m ≤ 0, ∀ y, c * ((t:ℝ)+‖m‖+‖y‖)^(-p) ≤ f m y) →
      K * (t:ℝ)^(3-p) ≤ ∑ m ∈ negative L, Field.Plane.weight L m * ∑' y, f m y := by
  refine ⟨c*3^(-p)/2,by positivity,fun t ht L hL f hs hf => ?_⟩
  have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hpos (m : ℤ) (hm : m ≤ 0) (y : Tangent) : 0 ≤ f m y :=
    (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _)).trans (hf m hm y)
  let V := Ioc (-(t:ℤ)) 0
  have hV : V ⊆ negative L := by
    intro m hm
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    refine negative_mem.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,h₂⟩ <;> omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hV fun m hm _ =>
    mul_nonneg (weight_nonneg L m) (tsum_nonneg (hpos m (negative_mem.mp hm).2)))
  let W : Finset Tangent := Fintype.piFinset fun _ => Icc (-(t:ℤ)) t
  have hcard : (t:ℝ)^2 ≤ (W.card:ℝ) := by
    have hq : W.card = (2*t+1)^2 := by
      rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Int.card_Icc]
      congr 1
      omega
    rw [hq]
    exact_mod_cast Nat.pow_le_pow_left (show t ≤ 2*t+1 by omega) 2
  have hrow (m : ℤ) (hm : m ∈ V) : c*3^(-p)/2 * (t:ℝ)^(2-p) ≤
      Field.Plane.weight L m * ∑' y, f m y := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
    have hw := weight_lower ht hL (mem_Icc.mpr ⟨h₁.le,h₂⟩)
    have hmt : ‖m‖ ≤ (t:ℝ) := by
      rw [Int.norm_eq_abs]
      have : |m| ≤ t := abs_le.mpr ⟨h₁.le,by omega⟩
      exact_mod_cast this
    have hb : ∀ y ∈ W, c*(3^(-p)*(t:ℝ)^(-p)) ≤ f m y := by
      intro y hy
      have hy' : ‖y‖ ≤ (t:ℝ) := by
        refine (pi_norm_le_iff_of_nonneg ht₀.le).mpr fun i => ?_
        rw [Int.norm_eq_abs]
        have : |y i| ≤ t := abs_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hy i))
        exact_mod_cast this
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (hf m h₂ y)
      rw [← Real.mul_rpow (by norm_num) ht₀.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hmt,hy'])
        (by linarith only [hp])
    have h₃ : (t:ℝ)^2 * (c*(3^(-p)*(t:ℝ)^(-p))) ≤ ∑' y, f m y := by
      refine le_trans ?_ ((hs m h₂).sum_le_tsum W fun y _ => hpos m h₂ y)
      refine le_trans ?_ (card_nsmul_le_sum W _ _ hb)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    refine le_trans (le_of_eq ?_) (mul_le_mul hw h₃ (by positivity) (weight_nonneg L m))
    rw [sub_eq_add_neg,Real.rpow_add ht₀,Real.rpow_ofNat]
    ring
  refine le_trans ?_ (card_nsmul_le_sum V _ _ hrow)
  have hVc : V.card = t := by rw [Int.card_Ioc]; omega
  rw [hVc,nsmul_eq_mul]
  refine le_of_eq ?_
  rw [show (3:ℝ)-p = 1+(2-p) by ring,Real.rpow_add ht₀,Real.rpow_one]
  ring

theorem strip_low {p : ℝ} (hp : 2 < p) {f : Point 2 → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : Tendsto (fun x => radius x ^ p * f x) (comap radius atTop) (𝓝 a)) :
    ∃ K > (0:ℝ), ∀ᶠ t : ℕ in atTop,
      (∀ j ≤ (0:ℤ), Summable (fun y => f (spot t j y))) ∧
      ∀ L : ℕ, 4*t ≤ L → K * (t:ℝ)^(3-p) ≤
        ∑ j ∈ negative L, Field.Plane.weight L j * ∑' y, f (spot t j y) := by
  obtain ⟨K,hK,hk⟩ := below_low (p := p) (c := (a/2)*4^(-p)) (by linarith only [hp]) (by positivity)
  obtain ⟨_,_,hb⟩ := layer_low hp (C := 2*a) (by positivity)
  have he := hf.eventually (Ioo_mem_nhds (show a/2 < a by linarith) (show a < 2*a by linarith))
  obtain ⟨b,hb'⟩ := eventually_atTop.mp (eventually_comap.mp he)
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop b)] with t ht he'
  have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hh (j : ℤ) (hj : j ≤ 0) (y : Tangent) :
      (a/2) * radius (spot t j y)^(-p) ≤ f (spot t j y) ∧
      |f (spot t j y)| ≤ 2*a * radius (spot t j y)^(-p) := by
    have hh := hb' _ (le_trans he' (height t hj y)) _ rfl
    have hr := ht₀.trans_le (height t hj y)
    have hq := Real.rpow_pos_of_pos hr p
    have h₁ : a/2 / radius (spot t j y)^p ≤ f (spot t j y) := (div_le_iff₀' hq).mpr hh.1.le
    have h₂ : f (spot t j y) ≤ 2*a / radius (spot t j y)^p := (le_div_iff₀' hq).mpr hh.2.le
    rw [div_eq_mul_inv,← Real.rpow_neg hr.le] at h₁ h₂
    refine ⟨h₁,?_⟩
    rwa [abs_of_nonneg ((mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _)).trans h₁)]
  have hs (j : ℤ) (hj : j ≤ 0) : Summable (fun y => f (spot t j y)) :=
    (hb t ht j hj _ fun y => (hh j hj y).2).1
  refine ⟨hs,fun L hL => hk t ht L hL (fun j y => f (spot t j y)) hs ?_⟩
  intro j hj y
  have hr := ht₀.trans_le (height t hj y)
  refine le_trans ?_ (hh j hj y).1
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos hr (upper_distance ht hj y) (by linarith only [hp])

theorem transfer_low {p : ℝ} (hp : 5 < p) {f : Site → ℝ} (hz : HasSum f 0) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, |f i| ≤ C * (1+‖i‖)^(-p)) :
    HasSum (Field.Plane.cross f) 0 ∧ Summable (fun m : ℤ => (m:ℝ)^2 * |Field.Plane.cross f m|) ∧
      ∀ m : ℤ, Summable fun y => f (site m y) := by
  have he : HasSum (fun v : ℤ × Tangent => f (site v.1 v.2)) 0 := siteEquiv.hasSum_iff.mpr hz
  have hf (m : ℤ) : Summable fun y => f (site m y) := he.summable.prod_factor m
  refine ⟨he.prod_fiberwise (fun m => (hf m).hasSum),?_,hf⟩
  obtain ⟨B,hB,hb⟩ := plane_sum (p := p) (by linarith only [hp])
  obtain ⟨_,_,hl⟩ := line_sum (q := p-4) (by linarith only [hp])
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((hl 1 le_rfl).1.mul_left (C * 2^p * B))
  intro m
  have hm₀ : 0 < 1+‖m‖ := by positivity
  obtain ⟨hs,ht⟩ := hb (1+‖m‖) (le_add_of_nonneg_right (norm_nonneg _))
  have hrow (y : Tangent) : ‖f (site m y)‖ ≤ C*2^p*((1+‖m‖)+‖y‖)^(-p) := by
    have hq : 0 < (1+‖m‖)+‖y‖ := by positivity
    have hm : ((1+‖m‖)+‖y‖)/2 ≤ 1 + ‖site m y‖ := by
      rw [site_norm]
      linarith only [le_max_left ‖m‖ ‖y‖,le_max_right ‖m‖ ‖y‖]
    have hw := Real.rpow_le_rpow_of_nonpos (half_pos hq) hm (show -p ≤ 0 by linarith only [hp])
    rw [Real.div_rpow hq.le zero_le_two,div_eq_mul_inv,← Real.rpow_neg zero_le_two,neg_neg] at hw
    rw [Real.norm_eq_abs]
    refine ((h _).trans (mul_le_mul_of_nonneg_left hw hc)).trans_eq ?_
    ring
  have h₁ : |Field.Plane.cross f m| ≤ C*2^p*B*(1+‖m‖)^(2-p) := by
    rw [Field.Plane.cross,← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (hf m).norm).trans
      (((hf m).norm.tsum_le_tsum hrow (hs.mul_left _)).trans ?_)
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)
  have h₂ : (m:ℝ)^2 ≤ (1+‖m‖)^(2:ℝ) := by
    rw [Real.rpow_ofNat,Int.norm_eq_abs,← sq_abs (m:ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) 2
  refine (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add hm₀]
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
