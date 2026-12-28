module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Chance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Supply

/-! A uniform short-segment loss for the ordinary height test.
Choose the intact enlargement first. The wave amplitude and the
tolerance can then be specified before choosing the number and
spacing of the internal ordinary scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open Scaling.Thermal Scaling.Thermal.Length
open NonGaussian.Height (dyadic_le center)
open Critical (slidingConstant slidingConstant_pos)
open scoped ENNReal

variable {c d α K θ A : ℝ} {H B : ℕ}

theorem spacing (hα : 0 < α) (hK : 2 ≤ K) (hB : 2 ≤ B) :
    ∃ l n : ℕ, 1 ≤ l ∧ 1 ≤ n ∧ ∀ v u : ℕ, u+l ≤ v →
      ∃ r, Room α K (2^v) u B n r := by
  obtain ⟨n,hn,he⟩ := make_room hα hB
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt
    (max (8*(n:ℝ)) (4*(n:ℝ)*(K+1))) (one_lt_two : (1:ℝ) < 2)
  refine ⟨l+1,n,by omega,hn,fun v u hu => ⟨_,he K hK _ _ ?_ ?_⟩⟩
  · have h := (max_le_iff.mp hl.le).1.trans (dyadic_le (by omega : l ≤ v))
    exact_mod_cast h
  rw [Nat.cast_pow,Nat.cast_two]
  exact (mul_le_mul_of_nonneg_right (max_le_iff.mp hl.le).2 (by positivity)).trans
    (by rw [← pow_add]; exact dyadic_le (by omega))

theorem repetitions (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p ≤ fraction d (72*slidingConstant) n ∧
      ∀ j ≥ m, ENNReal.ofReal (1-p)^j ≤ ENNReal.ofReal (1/2) := by
  let p := min 1 (fraction d (72*slidingConstant) n)
  have hp : 0 < p := lt_min one_pos (fraction_pos hd
    (mul_pos (by norm_num) slidingConstant_pos) hn)
  have hu : p ≤ 1 := min_le_left ..
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2)
    (show 1-p < 1 by linarith only [hp])
  refine ⟨m+1,by omega,p,hp.le,hu,min_le_right ..,fun j hj => ?_⟩
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hu)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_of_le_one (sub_nonneg.mpr hu)
    (sub_le_self _ hp.le) (by omega : m ≤ j)).trans hm.le)

theorem window_of_wide (hd : 0 < d) (hH : 12 ≤ H)
    (hw : ∀ β : Band, ∀ s : ℕ, 1 ≤ s → Remote.Inner β c s → Remote.Wide β d H s)
    (hK : (H:ℝ)+1 ≤ K) (hA : 0 ≤ A) (hθ : θ ∈ Set.Ioc (0:ℝ) (1/10000)) :
    ∃ m l : ℕ, 1 ≤ m ∧ 1 ≤ l ∧ Window c H K A θ m l := by
  have hH' : (12:ℝ) ≤ H := by exact_mod_cast hH
  have hK' : 2 ≤ K := by linarith only [hK,hH']
  obtain ⟨B,hB⟩ := collar
  obtain ⟨l,n,hl,hn,hs⟩ := spacing (tolerance_bounds hA hθ).1 hK'
    (show 2 ≤ B by have := hB.1; omega)
  obtain ⟨m,hm,p,hp,hp',hf,hmul⟩ := repetitions hd hn
  refine ⟨m,l,hm,hl,⟨?_⟩⟩
  intro I E fi fe di g q loc P T β Z x s F r L hi hF hr hL hj ht a
  have h₀ (z) (hz : z ∈ L) := hs z.1 z.2 (ht z hz).2.1
  have h₁ (z) (hz : z ∈ L) : z.2 ≤ z.1 := by have := (ht z hz).2.1; omega
  have h₂ := hi.repeat_bound hB hK hK' hd hp hp' hf
    (unit_norm (hF.pos (center s.v x))).le a hL
    (fun z hz => ⟨h₁ z hz,(ht z hz).2.2.1,hw _ _ (one_le_pow₀ one_le_two) (ht z hz).2.2.2,h₀ z hz⟩)
  refine half_discount ?_ (h₂.trans (mul_le_mul_left (hmul _ hj) _))
  intro b hb w
  exact chance_le hA hθ hF hr
    (fun z hz => ⟨(ht z hz).1,h₁ z hz,(ht z hz).2.2.1,h₀ z hz⟩) ((hi.exact _).mp hb) w


theorem windows (hc : 0 < c) :
    ∃ H₀ : ℕ, 12 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ K : ℝ, (H:ℝ)+1 ≤ K → ∀ A ≥ (0:ℝ),
    ∀ θ ∈ Set.Ioc (0:ℝ) (1/10000), ∃ m l : ℕ, 1 ≤ m ∧ 1 ≤ l ∧ Window c H K A θ m l := by
  obtain ⟨d,hd,H₀,hH,hw⟩ := Remote.wide hc
  exact ⟨H₀,hH,fun H hH' _ hK _ hA _ hθ =>
    window_of_wide hd (hH.trans hH') (hw H hH') hK hA hθ⟩

theorem exists_window (hc : 0 < c) :
    ∃ H : ℕ, 12 ≤ H ∧ ∀ K : ℝ, (H:ℝ)+1 ≤ K → ∀ A ≥ (0:ℝ),
    ∀ θ ∈ Set.Ioc (0:ℝ) (1/10000), ∃ m l : ℕ, 1 ≤ m ∧ 1 ≤ l ∧ Window c H K A θ m l := by
  obtain ⟨H,hH,hw⟩ := windows hc
  exact ⟨H,hH,hw H le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
