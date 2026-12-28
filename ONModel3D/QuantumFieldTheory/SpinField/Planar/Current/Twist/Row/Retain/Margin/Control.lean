module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Harm

/-! Use the free-volume estimate with twice as many labels to leave
room for an error at the graph's full radii. The resulting variance
and shortage bounds control the loss along an arbitrary incoming leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin

section Loss

open MeasureTheory NonGaussian Bridge Bridge.Chain Bridge.Chain.Projection
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {q : I → ℝ} {D : Finset I} {m t C : ℝ} {n k : ℕ}

structure Control (g : Bridge.Graph I E) (q : I → ℝ) (D : Finset I) (n : ℕ) : Prop where
  nonneg : 0 ≤ q
  upper : q ≤ 1
  mass : 0 < mag g 1 D
  cost : (n:ℝ) * (mag g 1 D - mag g q D) ≤ 2 * mag g 1 D
  margin : (n:ℝ) * Real.sqrt (shortage g (flat D) q) ≤ 12 * mag g 1 D

theorem Control.ordinary (h : Control g q D n) (a : I) :
    (n:ℝ) * outer g q a D (fun r => mag g q D - mag g r D) ≤
      24 * mag g 1 D * Chain.row g q a D := by
  refine (mul_le_mul_of_nonneg_left (weak_flat g h.nonneg a D) (Nat.cast_nonneg n)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h.margin (Chain.row_nonneg g q a D)]

theorem Control.second (h : Control g q D n) :
    (n:ℝ) * (family g (flat D) 2 1 - family g (flat D) 2 q) ≤ 16 * mag g 1 D ^ 2 := by
  have hs := shortage_nonneg g (flat_nonneg D) q
  have hs' := shortage_nonneg g (flat_nonneg D) 1
  rw [shortage,variance_flat] at hs'
  have hr : Real.sqrt (shortage g (flat D) q) ≤ mag g 1 D := by
    rw [Real.sqrt_le_iff,shortage,variance_flat]
    exact ⟨h.mass.le,(sub_le_self _ (family_nonneg g (flat_nonneg D) 2 q)).trans
      (pow_le_pow_left₀ (mag_nonneg g q D) (mag_mono g h.upper D) _)⟩
  have hc := mul_le_mul h.margin hr (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) h.mass.le)
  rw [mul_assoc,Real.mul_self_sqrt hs,shortage,variance_flat] at hc
  have hu := mul_le_mul_of_nonneg_right h.cost h.mass.le
  linarith only [hc,hu,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hs',
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (mag g 1 D - mag g q D))]

theorem Control.pairs (h : Control g q D n) (a : I) :
    (n:ℝ) * outer g q a D (fun r => (family g (flat D) 2 1 - family g (flat D) 2 r)/mag g 1 D) ≤
      64 * mag g 1 D * Chain.row g q a D := by
  have hm := h.mass
  have hr := Chain.row_nonneg g q a D
  have hc := continuous_family g (flat D) 2
  have hs : (fun r => family g (flat D) 2 1 - family g (flat D) 2 r) = fun r =>
      (family g (flat D) 2 1 - family g (flat D) 2 q) +
        (family g (flat D) 2 q - family g (flat D) 2 r) := by funext r; ring
  have hw := weak_pair_flat g h.nonneg a D
  have ho := h.ordinary a
  have hn : 0 ≤ outer g q a D (fun r => mag g q D - mag g r D) := by
    refine Finset.sum_nonneg fun b _ => integral_nonneg_of_ae ?_
    exact (Marked.law_bound g a b h.nonneg).mono fun t ht => sub_nonneg.mpr (mag_mono g ht.2 D)
  have hq : Continuous fun r => family g (flat D) 2 q - family g (flat D) 2 r := continuous_const.sub hc
  rw [outer_div,hs,outer_add g h.nonneg a D
    (F := fun _ => family g (flat D) 2 1 - family g (flat D) 2 q)
    (H := fun r => family g (flat D) 2 q - family g (flat D) 2 r) continuous_const hq,
    outer_const g h.nonneg,← mul_div_assoc,div_le_iff₀ hm,mul_add]
  have h₁ := mul_le_mul_of_nonneg_right h.second hr
  have h₂ : (n:ℝ) * outer g q a D (fun r => family g (flat D) 2 q - family g (flat D) 2 r) ≤
      48 * mag g 1 D * mag g 1 D * Chain.row g q a D := by
    have hp := mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mag_mono g h.upper D) zero_le_two) hn)) (Nat.cast_nonneg (α := ℝ) n)
    have := mul_le_mul_of_nonneg_left ho (show 0 ≤ 2 * mag g 1 D by positivity)
    linarith only [hp,this]
  linarith only [h₁,h₂]

theorem Control.after (h : Control g q D n)
    (hm : 0 < m) (ht : 1 ≤ t) (hk : (n:ℝ) ≤ t^(k+1)) (hC : 0 ≤ C)
    (hu : (n:ℝ) * damage g D D m q ≤ (4+C) * t * mag g 1 D)
    (hv : timeMoment g q D D m (k+1) ≤ C * mag g q D) (a : I) :
    (n:ℝ) * outer g q a D (damage g D D m) ≤
      (52+2*C) * t * mag g 1 D * Chain.row g q a D := by
  have ht' := zero_lt_one.trans_le ht
  have hr := Chain.row_nonneg g q a D
  have hc := cutoff g h.nonneg h.upper a D D hm ht' k
  have hi := mul_le_mul_of_nonneg_right (tail_ratio ht' hk)
    (mul_nonneg (mul_nonneg hC h.mass.le) hr)
  have hj := mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
    (mag_mono g h.upper D) hC)) (show 0 ≤ (n:ℝ)*(Chain.row g q a D/t^k) by positivity)
  rw [damage_eq g h.nonneg]
  simp only [div_eq_mul_inv] at hi hj hc ⊢
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n),hj,hi,h.ordinary a,
    mul_le_mul_of_nonneg_left (h.ordinary a) ht'.le,
    mul_le_mul_of_nonneg_right hu hr,
    le_mul_of_one_le_left (mul_nonneg h.mass.le hr) ht]

theorem Control.harmed (h : Control g q D n)
    (hm : 0 < m) (ht : 1 ≤ t) (hk : (n:ℝ) ≤ t^(k+1)) (hC : 0 ≤ C)
    (hu : (n:ℝ) * damage g D D m q ≤ (4+C) * t * mag g 1 D)
    (hv : timeMoment g q D D m (k+1) ≤ C * mag g q D) (a : I) :
    (n:ℝ) * outer g q a D (harm g D D m) ≤
      (100+2*(8+C)) * t * mag g 1 D * Chain.row g q a D := by
  have he : harm g D D m = fun r => damage g D D m r +
      (family g (flat D) 2 1 - family g (flat D) 2 r)/mag g 1 D := rfl
  have hc : Continuous fun r => (family g (flat D) 2 1 - family g (flat D) 2 r)/mag g 1 D :=
    (continuous_const.sub (continuous_family g (flat D) 2)).div_const _
  rw [he,outer_add g h.nonneg a D (F := damage g D D m)
    (H := fun r => (family g (flat D) 2 1 - family g (flat D) 2 r)/mag g 1 D)
    (continuous_damage g D D m) hc,mul_add]
  have hp := h.pairs a
  have := le_mul_of_one_le_left (mul_nonneg h.mass.le (Chain.row_nonneg g q a D)) ht
  linarith only [h.after hm ht hk hC hu hv a,hp,this]

theorem total_harm (g : Bridge.Graph I E) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (a : I) (D : Finset I) (hm : 0 < m) :
    (∑ b ∈ D, Marked.total g q a b (fun r => ENNReal.ofReal (harm g D D m r))) =
      ENNReal.ofReal (outer g q a D (harm g D D m)) := by
  have hn (b) : ∀ᵐ t ∂Marked.law g q a b,
      0 ≤ harm g D D m (t 0) :=
    (Marked.law_bound g a b hq).mono fun _ ht =>
      Chain.harm_nonneg g ht.1 (ht.2.trans hQ) hm _ _
  have hs (b) : 0 ≤ Chain.see g q a b (harm g D D m) :=
    integral_nonneg_of_ae (hn b)
  rw [Chain.outer,ENNReal.ofReal_sum_of_nonneg (fun b _ => hs b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Marked.law_total _ _ _ _ (continuous_harm g D D m).measurable.ennreal_ofReal, Chain.see,
    ofReal_integral_eq_lintegral_ofReal (Chain.integrable_end g hq a b
      (Chain.continuous_harm ..)) (hn b)]

end Loss

section Reserve

open Filter NonGaussian Bridge Bridge.Chain Bridge.Chain.Projection
open LeeYang.Collision (double)
open scoped Topology

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {q : I → ℝ} {D : Finset I}
    {Y : List I → Prop} {m t C e ε V : ℝ} {n k : ℕ}

/-- Use half as many labels as are permitted by the free-volume loss
estimate. The extra eighth of the moment pays for the graph error. -/
theorem reserve (h : Protected g q D Y e (2*n)) (hn : 2 ≤ n) :
    5 * mag g 1 D ^ n ≤ 8 * double (power g (flat D) q) n := by
  have hh := (comparison g (flat_nonneg D) h.nonneg h.upper h.confined h.kept h.cost).double n
  rw [variance_flat,flat_weight] at hh
  have hp := h.loss
  rw [Nat.cast_mul,Nat.cast_two] at hp
  have hc := mul_le_mul_of_nonneg_right hp (pow_nonneg h.mass.le n)
  have he : 8 * (double (power g (flat D) 1) n - double (power g (flat D) q) n)
      ≤ mag g 1 D ^ n := by
    apply (mul_le_mul_iff_right₀ h.mass).mp
    linarith only [hh,hc]
  have hs : 3 * mag g 1 D ^ n ≤ 4 * double (power g (flat D) 1) n := by
    obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    rw [← variance_flat]
    refine start_lower g (flat_nonneg D) (by rw [variance_flat]; exact h.mass) ?_
    rw [variance_flat]
    have hv : (j:ℝ) + 2 ≤ (↑(2*(j+2):ℕ):ℝ) := by exact_mod_cast (show j+2 ≤ 2*(j+2) by omega)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv 2)
      (shortage_nonneg g (flat_nonneg D) 1)).trans h.small
  linarith only [hs,he]

structure Allowance (n : ℕ) (m V ε : ℝ) : Prop where
  ordinary : 2 * (n:ℝ) * ε ≤ V
  mark : 2 * (n:ℝ) * (ε / m) ≤ V
  bound : ∀ W : ℝ, V ≤ W → (W + ε)^n ≤ (5/4) * W^n

theorem allowance (n : ℕ) (m : ℝ) (hV : 0 < V) :
    ∃ ε : ℝ, 0 < ε ∧ Allowance n m V ε := by
  have h₁ : ∀ᶠ u : ℝ in 𝓝[>] 0, 2 * (n:ℝ) * u < V :=
    (show ContinuousWithinAt (fun u : ℝ => 2 * (n:ℝ) * u) (Set.Ioi 0) 0 by
      fun_prop).eventually (gt_mem_nhds (by simpa using hV))
  have h₂ : ∀ᶠ u : ℝ in 𝓝[>] 0, 2 * (n:ℝ) * (u / m) < V :=
    (show ContinuousWithinAt (fun u : ℝ => 2 * (n:ℝ) * (u / m)) (Set.Ioi 0) 0 by
      fun_prop).eventually (gt_mem_nhds (by simpa using hV))
  have h₃ : ∀ᶠ u : ℝ in 𝓝[>] 0, (1 + u / V)^n < 5/4 :=
    (show ContinuousWithinAt (fun u : ℝ => (1 + u / V)^n) (Set.Ioi 0) 0 by
      fun_prop).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε,hε,ha,hb,hc⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from
    self_mem_nhdsWithin).and (h₁.and (h₂.and h₃))).exists
  refine ⟨ε,hε,ha.le,hb.le,fun W hW => ?_⟩
  have hw := hV.trans_le hW
  rw [show W+ε = (1+ε/W)*W by rw [add_mul,one_mul,div_mul_cancel₀ _ hw.ne'],mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_left hε.le hV hW)) _).trans hc.le) (by positivity)

variable {J F : Type} [Fintype J] [Fintype F] [DecidableEq J]
    {G : Bridge.Graph J F} {r : J → ℝ} {T : Finset J} {Z : List J → Prop}

theorem compare (hh : Protected G r T Z e (2*n)) (hn : 2 ≤ n)
    (ha : Allowance n m V ε) (hV : V ≤ mag G 1 T)
    (hq : 0 ≤ q) (hu : q ≤ 1)
    (hm : 0 < m) (ht : 1 ≤ t) (hC : 0 ≤ C)
    (hl : mag G r T ≤ mag g q D)
    (hl' : probe G r T T ≤ probe g q D D)
    (hb : double (power G (flat T) r) n ≤ double (power g (flat D) q) n)
    (he : mag g 1 D ≤ mag G 1 T + ε)
    (he' : probe g 1 D D ≤ probe G 1 T T + ε)
    (hd : (↑(2*n:ℕ):ℝ) * damage G T T m r ≤ (2+C) * t * mag G 1 T) :
    Control g q D n ∧ (n:ℝ) * damage g D D m q ≤ (4+C) * t * mag g 1 D := by
  have hv := hh.deterministic
  have hv' : mag G 1 T ≤ 2 * mag g 1 D := by
    have hi : (2:ℝ) ≤ (↑(2*n:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ 2*n by omega)
    have hj := (mul_le_mul_of_nonneg_right hi
      (sub_nonneg.mpr (mag_mono G hh.upper T))).trans hv
    linarith only [hj,hl,mag_mono g hu D]
  have hp : 0 < mag g 1 D := by linarith only [hh.mass,hv']
  rw [Nat.cast_mul,Nat.cast_two] at hv hd
  have ho := ha.ordinary.trans hV
  refine ⟨⟨hq,hu,hp,?_,?_⟩,?_⟩
  · have hloss : mag g 1 D - mag g q D ≤ mag G 1 T - mag G r T + ε := by
      linarith only [he,hl]
    linarith only [mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg (α := ℝ) n),hv,hv',ho]
  · rw [← variance_flat]
    refine sample_result g (flat_nonneg D) hu hn (by rw [variance_flat]; exact hp) ?_
    rw [variance_flat]
    have hu' := (pow_le_pow_left₀ hp.le he n).trans (ha.bound _ hV)
    linarith only [hu',reserve hh hn,hb]
  have h₁ : probe g 1 D D - probe g q D D ≤ probe G 1 T T - probe G r T T + ε := by
    linarith only [he',hl']
  have h₂ := div_le_div_of_nonneg_right h₁ hm.le
  rw [add_div] at h₂
  have h₃ : damage g D D m q ≤ damage G T T m r + ε + ε/m := by
    unfold damage
    linarith only [h₂,he,hl]
  have h₄ := mul_le_mul_of_nonneg_left hv' (show 0 ≤ (2+C)*t by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) n),
    hd,h₄,ho,ha.mark.trans hV,hv',le_mul_of_one_le_left hp.le ht]

end Reserve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin
end
