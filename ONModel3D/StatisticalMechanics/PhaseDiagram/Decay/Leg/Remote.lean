module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Regular

/-! Double labels at an inner scale and far windows of one sign at a record,
arrival/remote.md (1), (2). A far window costs the inverse square root of the ordinary
axial value at the inner scale, for arbitrarily distant scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open MeasureTheory
open Growth hiding Exchange
open Duration (Window windowed unit two windowed_unit)
open Tensor (shell)
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- A window of the size of a normalized ordinary label at the radius `s`. -/
structure FarWindow (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (a H : ℝ)
    (L s : ℕ) (f : Window) : Prop where
  nonneg : 0 ≤ f
  ne_zero : f ≠ 0
  support : ∀ x, f x ≠ 0 → x ∈ shell a L s
  height : ∀ x, f x ≤ H / ((s:ℝ) ^ 3 * axial i j ν s)

theorem FarWindow.le_uniform {a H : ℝ} {L s : ℕ} {f : Window} (hf : FarWindow i j ν a H L s f) :
    f ≤ uniform (shell a L s) (H / ((s:ℝ) ^ 3 * axial i j ν s)) := by
  intro x
  rw [uniform,Finsupp.indicator_apply]
  split_ifs with hx
  · exact hf.height x
  · exact (not_not.mp fun h => hx (hf.support x h)).le

theorem card_shell {a : ℝ} {L s : ℕ} (hs : 1 ≤ s) :
    ((shell a L s).card : ℝ) ≤ (2 * L + 1) ^ 3 * (s:ℝ) ^ 3 := by
  have h : (shell a L s).card ≤ (2 * (L * s) + 1) ^ 3 := by
    rw [← Pressure.box_card]; exact Finset.card_filter_le _ _
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  calc ((shell a L s).card : ℝ) ≤ ((2 * (L * s) + 1) ^ 3 : ℕ) := by exact_mod_cast h
    _ ≤ ((2 * L + 1) * s : ℝ) ^ 3 := by
        push_cast
        refine pow_le_pow_left₀ (by positivity) ?_ 3
        nlinarith
    _ = _ := by ring

/-- A bounded translation keeps the shell. -/
theorem shell_shift {a : ℝ} {L s t : ℕ} {v x : Site} (hv : v ∈ shell a L s) (hx : radius x ≤ t)
    (ht : (t:ℝ) ≤ a / 2 * s) (ht' : t ≤ s) : v - x ∈ shell (a / 2) (L + 1) s := by
  obtain ⟨h₁,h₂⟩ := mem_shell.mp hv
  have h₃ := radius_triangle v x 0
  rw [sub_zero,sub_zero] at h₃
  have h₄ : radius (v - x) ≤ radius v + radius x := by
    have := radius_add v (-x)
    rwa [radius_neg,← sub_eq_add_neg] at this
  refine mem_shell.mpr ⟨?_,?_⟩
  · calc radius (v - x) ≤ L * s + s := by omega
      _ = (L + 1) * s := by ring
  · have h₅ : (radius v : ℝ) ≤ radius (v - x) + radius x := by exact_mod_cast h₃
    have h₆ : (radius x : ℝ) ≤ t := by exact_mod_cast hx
    linarith

section Readings

variable (h : BoundaryState β ν) (hij : i ≠ j) {a H : ℝ} {L s : ℕ}
include h hij

theorem far_two {f : Window} (hf : FarWindow i j ν a H L s f) (z : Site) :
    two i j ν (unit z) f ≤ ∑ t ∈ shell a L s,
      H / ((s:ℝ) ^ 3 * axial i j ν s) * charge i j 1 ν (t - z) := by
  rw [← two_uniform (profile h hij)]
  exact negative_mono h hij (P := {unit z}) (M := 0)
    (by simpa using unit_nonneg z) (by simp) hf.le_uniform

theorem far_triple {f : Window} (hf : FarWindow i j ν a H L s f) (x z : Site) :
    windowed i j ν {unit x,unit x} {unit z,f} ≤ ∑ t ∈ shell a L s,
      H / ((s:ℝ) ^ 3 * axial i j ν s) * triple i j ν x z t := by
  rw [← triple_uniform,Multiset.pair_comm (unit z),Multiset.pair_comm (unit z)]
  exact negative_mono h hij (P := {unit x,unit x}) (M := {unit z})
    (by simpa using unit_nonneg x) (by simpa using unit_nonneg z) hf.le_uniform

theorem far_both {f g : Window} (hf : FarWindow i j ν a H L s f) (hg : FarWindow i j ν a H L s g)
    (hH : 0 ≤ H) (x : Site) :
    windowed i j ν {unit x,unit x} {f,g} ≤ ∑ t ∈ shell a L s, ∑ t' ∈ shell a L s,
      (H / ((s:ℝ) ^ 3 * axial i j ν s)) ^ 2 * triple i j ν x t t' := by
  have p := profile h hij
  let κ := H / ((s:ℝ) ^ 3 * axial i j ν s)
  have hκ : 0 ≤ κ := by have := p.pos s; unfold κ; positivity
  have hx : ∀ v ∈ ({unit x,unit x} : Multiset Window), 0 ≤ v := by simpa using unit_nonneg x
  have h₁ : windowed i j ν {unit x,unit x} {f,g} ≤
      windowed i j ν {unit x,unit x} {uniform (shell a L s) κ,g} :=
    negative_mono h hij (P := {unit x,unit x}) (M := {g}) hx (by simpa using hg.nonneg)
      hf.le_uniform
  refine h₁.trans ((windowed_uniform {unit x,unit x} {g} (shell a L s) κ).trans_le ?_)
  refine Finset.sum_le_sum fun t _ => ?_
  have h₂ := mul_le_mul_of_nonneg_left (far_triple h hij hg x t) hκ
  refine h₂.trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t' _ => by change κ * (κ * _) = κ ^ 2 * _; ring

end Readings

/-- Double labels in the box of radius `Λ * r` with separations at most `r`, and far windows
of one sign at a record `s`, arrival/remote.md (1). -/
theorem far_table (h : BoundaryState β ν) (hij : i ≠ j) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (C₀ : ℝ) {a H : ℝ} (ha : 0 < a) (hH : 0 < H) (L Λ n : ℕ) :
    ∃ (C : ℝ) (k s₀ : ℕ), 0 < C ∧ 1 ≤ k ∧ ∀ r s : ℕ, 1 ≤ r → s₀ ≤ s → k * r ≤ s →
      IsRecord (double i j ν) ρ C₀ s →
      ∀ {I O : Type} [DecidableEq I] [DecidableEq O] (x : I → Site) (d : I → ℕ) (f : O → Window)
        (X Y : Finset I) (Q : Finset O), (∀ o, FarWindow i j ν a H L s (f o)) →
        (∀ k, radius (x k) ≤ Λ * r) → (∀ k, 1 ≤ d k ∧ d k ≤ r) →
        (∀ k l, k ≠ l → d k ≤ max 1 (radius (x k - x l))) → Disjoint X Y →
        X.card + Y.card + Q.card ≤ n →
          windowed i j ν (doubledWindow x f X ∅) (doubledWindow x f Y Q) ≤
            C * (∏ k ∈ X ∪ Y, envelope i j ν ρ (d k)) * (√(axial i j ν r))⁻¹ ^ Q.card := by
  have p := profile h hij
  obtain ⟨A,k₁,s₁,hA,hk₁,hs₁,h₁⟩ := far_shell h hij hρ hρ' C₀ (half_pos ha) (L + 1)
  obtain ⟨Ap,hAp,h₂⟩ := triple_pair h hij hρ
  obtain ⟨Aq,hAq,h₃⟩ := amplitude_ratio h hij hρ hρ' C₀
  obtain ⟨m,hm⟩ := exists_nat_ge (2 / a)
  have hm₀ : 0 < m := by
    have : (0:ℝ) < m := (by positivity : 0 < 2 / a).trans_le hm
    exact_mod_cast this
  let Θ := m + L + 1
  obtain ⟨K₀,s₂,hK₀,hs₂,h₄⟩ := record_comparable h hij hρ C₀ Θ
  let S : ℝ := (2 * L + 1) ^ 3
  have hS : 0 < S := by unfold S; positivity
  let W := max 1 (S * H * K₀)
  have hW : 1 ≤ W := le_max_left _ _
  let E := (Θ:ℝ) ^ ρ * max C₀ 1
  have hE : 0 < E := by unfold E Θ; positivity
  let K := max 1 (max (H * A) (S ^ 2 * H ^ 2 * Ap * E * K₀ * Aq))
  have hK₁ : 1 ≤ K := le_max_left _ _
  obtain ⟨C,hC,h₅⟩ := table_bound h hij hρ n K
  let k := (Λ + 1) * (2 * k₁ + m + 1)
  refine ⟨C * W ^ n,k,max s₁ s₂,by positivity,Nat.mul_pos (by omega) (by omega),?_⟩
  intro r s hr hs hrs hrec I O _ _ x d f X Y Q hf hx hd hsep hXY hn
  have hs₁' : s₁ ≤ s := (le_max_left _ _).trans hs
  have hs₂' : s₂ ≤ s := (le_max_right _ _).trans hs
  have hgr := p.pos r
  have hgs := p.pos s
  have hs₀ : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  let G := √(axial i j ν r)
  have hG : 0 < G := Real.sqrt_pos.mpr hgr
  have hGG : G * G = axial i j ν r := Real.mul_self_sqrt hgr.le
  have hB := p.envelope_pos (ρ := ρ) hr
  let κ := H / ((s:ℝ) ^ 3 * axial i j ν s)
  have hκ : 0 < κ := by positivity
  have hκs : κ * ((s:ℝ) ^ 3 * axial i j ν s) = H := by unfold κ; field_simp
  let t := (Λ + 1) * r
  have htk : t * (2 * k₁ + m + 1) ≤ s := by
    refine le_trans (le_of_eq ?_) hrs
    unfold t k; ring
  have htm : m * t ≤ s := le_trans (by nlinarith [Nat.zero_le (t * (2 * k₁ + 1))]) htk
  have ht₁ : t ≤ s := (Nat.le_mul_of_pos_left t hm₀).trans htm
  have htk₁ : k₁ * (2 * t) ≤ s := le_trans (by nlinarith [Nat.zero_le (t * (m + 1))]) htk
  have hta : (t:ℝ) ≤ a / 2 * s := by
    have h₆ : (m * t : ℝ) ≤ s := by exact_mod_cast htm
    have h₇ : 1 ≤ a / 2 * m := by
      have := (div_le_iff₀ ha).mp hm
      linarith
    calc (t:ℝ) ≤ a / 2 * m * t := le_mul_of_one_le_left (Nat.cast_nonneg _) h₇
      _ = a / 2 * (m * t) := by ring
      _ ≤ _ := by gcongr
  let T := shell a L s
  have hT : (T.card : ℝ) ≤ S * (s:ℝ) ^ 3 := card_shell (by omega)
  -- the ordinary value and the smoothed amplitude at the far scale
  have range {v z : Site} (hv : v ∈ T) (hz : radius z ≤ t) : v - z ∈ shell (a / 2) (L + 1) s :=
    shell_shift hv hz hta ht₁
  have hfar {v z : Site} (hv : v ∈ T) (hz : radius z ≤ t) :
      s ≤ Θ * radius (v - z) ∧ radius (v - z) ≤ Θ * s := by
    obtain ⟨h₆,h₇⟩ := mem_shell.mp (range hv hz)
    constructor
    · have h₈ : 1 ≤ m * (a / 2) := by
        have := (div_le_iff₀ ha).mp hm
        linarith
      have h₉ : (s:ℝ) ≤ m * radius (v - z) := by
        calc (s:ℝ) ≤ m * (a / 2) * s := le_mul_of_one_le_left hs₀.le h₈
          _ = m * (a / 2 * s) := by ring
          _ ≤ _ := by gcongr
      have h₁₀ : s ≤ m * radius (v - z) := by exact_mod_cast h₉
      exact h₁₀.trans (Nat.mul_le_mul_right _ (by unfold Θ; omega))
    · exact h₆.trans (Nat.mul_le_mul_right _ (by unfold Θ; omega))
  have ordinary {v z : Site} (hv : v ∈ T) (hz : radius z ≤ t) :
      axial i j ν (radius (v - z)) ≤ K₀ * axial i j ν s :=
    (h₄ s hs₂' hrec _ (hfar hv hz).1 (hfar hv hz).2).1
  have hC₁ : 1 ≤ C₀ := record_constant p (by omega) hrec
  have smooth {e : ℕ} (he : s ≤ Θ * e) : envelope i j ν ρ e ≤ E * double i j ν s := by
    have he₁ : 1 ≤ e := Nat.pos_of_ne_zero fun h => by rw [h] at he; omega
    refine (envelope_near p hρ he₁ (by omega : 1 ≤ s) he (by unfold Θ; omega)).trans ?_
    refine (mul_le_mul_of_nonneg_left ((record_iff (by omega)).mp hrec) (by positivity)).trans ?_
    have := (p.double_pos s).le
    calc _ = (Θ:ℝ) ^ ρ * C₀ * double i j ν s := by ring
      _ ≤ _ := by unfold E; gcongr; exact le_max_left _ _
  let Z : Set Site := {z | radius z ≤ t}
  have rd : Reading i j ν ρ K G (envelope i j ν ρ r) Z f (fun _ => W / G) ∅ Q := by
    refine ⟨fun o => ⟨(hf o).nonneg,(hf o).ne_zero⟩,fun _ => by positivity,
      ⟨hG.le,Real.sqrt_le_one.mpr (p.le_one _)⟩,hB.le,fun o z hz => ?_,by simp,
      fun o y hy z hz hne => ?_,fun y hy o o' _ _ => ?_⟩
    · refine (far_two h hij (hf o) z).trans ?_
      rw [mul_div_cancel₀ _ hG.ne']
      refine le_trans ?_ (le_max_right _ _)
      calc _ ≤ T.card • (κ * (K₀ * axial i j ν s)) := Finset.sum_le_card_nsmul _ _ _ fun v hv =>
            mul_le_mul_of_nonneg_left ((p.axis_le _).trans (ordinary hv hz)) hκ.le
        _ ≤ S * (s:ℝ) ^ 3 * (κ * (K₀ * axial i j ν s)) := by
            rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hT (by positivity)
        _ = S * K₀ * (κ * ((s:ℝ) ^ 3 * axial i j ν s)) := by ring
        _ = _ := by rw [hκs]; ring
    · have hzy : 1 ≤ radius (z - y) := by
        by_contra hn
        exact hne (sub_eq_zero.mp (radius_eq_zero.mp (by omega)))
      have hzy' : radius (z - y) ≤ 2 * t := by
        have := radius_triangle z 0 y
        rw [sub_zero,zero_sub,radius_neg] at this
        have h₆ : radius y ≤ t := hy
        have h₇ : radius z ≤ t := hz
        omega
      have hEt := (p.envelope_pos (ρ := ρ) hzy).le
      have h₆ := h₁ s hs₁' hrec (z - y) hzy ((Nat.mul_le_mul_left k₁ hzy').trans htk₁)
      have h₇ : ∑ v ∈ T, triple i j ν y z v ≤
          A * ((s:ℝ) ^ 3 * axial i j ν s * envelope i j ν ρ (radius (z - y))) := by
        refine le_trans ?_ h₆
        calc ∑ v ∈ T, triple i j ν y z v = ∑ v ∈ T, triple i j ν 0 (z - y) (v - y) :=
              Finset.sum_congr rfl fun v _ => triple_translate h.stationary y z v
          _ = ∑ v ∈ T.image (fun v => v - y), triple i j ν 0 (z - y) v :=
              (Finset.sum_image fun _ _ _ _ h => sub_left_injective h).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr
              fun v hv => range hv hy) fun _ _ _ => p.triple_nonneg _ _ _
      refine (far_triple h hij (hf o) y z).trans ?_
      rw [← Finset.mul_sum]
      have h₈ : 1 ≤ max G √(axial i j ν (radius (z - y))) * (W / G) := by
        calc (1:ℝ) ≤ W := hW
          _ = G * (W / G) := (mul_div_cancel₀ _ hG.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      calc _ ≤ κ * (A * ((s:ℝ) ^ 3 * axial i j ν s * envelope i j ν ρ (radius (z - y)))) :=
            mul_le_mul_of_nonneg_left h₇ hκ.le
        _ = κ * ((s:ℝ) ^ 3 * axial i j ν s) * A * envelope i j ν ρ (radius (z - y)) := by ring
        _ = H * A * (envelope i j ν ρ (radius (z - y)) * 1) := by rw [hκs]; ring
        _ ≤ _ := mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
            (mul_le_mul_of_nonneg_left h₈ hEt) (by positivity) (by positivity)
    · have h₆ {v v' : Site} (hv : v ∈ T) (hv' : v' ∈ T) : triple i j ν y v v' ≤
          Ap * (E * double i j ν s) * (K₀ * axial i j ν s) := by
        have u₁ := hfar hv hy
        have u₂ := hfar hv' hy
        have pos {e : ℕ} (he : s ≤ Θ * e) : 1 ≤ e :=
          Nat.pos_of_ne_zero fun h => by rw [h] at he; omega
        refine (h₂ y v v' (pos u₁.1) (pos u₂.1)).trans ?_
        have hmin : s ≤ Θ * min (radius (v - y)) (radius (v' - y)) := by
          rcases min_choice (radius (v - y)) (radius (v' - y)) with e | e <;> rw [e]
          exacts [u₁.1,u₂.1]
        have h₇ : √(axial i j ν (radius (v - y))) * √(axial i j ν (radius (v' - y))) ≤
            K₀ * axial i j ν s := by
          rw [← Real.mul_self_sqrt (by positivity : 0 ≤ K₀ * axial i j ν s)]
          exact mul_le_mul (Real.sqrt_le_sqrt (ordinary hv hy))
            (Real.sqrt_le_sqrt (ordinary hv' hy)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have := (p.double_pos s).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (smooth hmin) hAp.le) h₇ (by positivity)
          (by positivity)
      refine (far_both h hij (hf o) (hf o') hH.le y).trans ?_
      have hb := p.double_pos s
      have h₇ := h₃ r s hr (by unfold t at ht₁; nlinarith [Nat.zero_le (Λ * r)]) hrec
      calc _ ≤ T.card • (T.card • (κ ^ 2 * (Ap * (E * double i j ν s) * (K₀ * axial i j ν s)))) :=
            Finset.sum_le_card_nsmul _ _ _ fun v hv => Finset.sum_le_card_nsmul _ _ _
              fun v' hv' => mul_le_mul_of_nonneg_left (h₆ hv hv') (by positivity)
        _ = (T.card:ℝ) ^ 2 * (κ ^ 2 * (Ap * (E * double i j ν s) * (K₀ * axial i j ν s))) := by
            rw [nsmul_eq_mul,nsmul_eq_mul]; ring
        _ ≤ (S * (s:ℝ) ^ 3) ^ 2 * (κ ^ 2 * (Ap * (E * double i j ν s) * (K₀ * axial i j ν s))) := by
            gcongr
        _ = S ^ 2 * Ap * E * K₀ * (κ * ((s:ℝ) ^ 3 * axial i j ν s)) ^ 2 *
              (double i j ν s / axial i j ν s) := by field_simp
        _ = S ^ 2 * H ^ 2 * Ap * E * K₀ * (double i j ν s / axial i j ν s) := by rw [hκs]; ring
        _ ≤ S ^ 2 * H ^ 2 * Ap * E * K₀ * (Aq * (envelope i j ν ρ r / axial i j ν r)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← mul_div_assoc,div_le_div_iff₀ hgs hgr]
            linarith
        _ = S ^ 2 * H ^ 2 * Ap * E * K₀ * Aq * (envelope i j ν ρ r * (1 / G * (1 / G))) := by
            rw [← hGG]; field_simp
        _ ≤ K * (envelope i j ν ρ r * (W / G * (W / G))) := by
            have : 1 / G ≤ W / G := div_le_div_of_nonneg_right hW hG.le
            refine mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) ?_ (by positivity)
              (by positivity)
            gcongr
  have hfin := h₅ x d f (fun _ => W / G) G (envelope i j ν ρ r) Z X Y ∅ Q rd (fun k => (hd k).1)
    (fun k e he => by
      have h₆ := radius_add (x k) (axis e)
      rw [radius_axis] at h₆
      have h₇ := hx k
      have h₈ := (hd k).2
      change radius (x k + axis e) ≤ (Λ + 1) * r
      calc _ ≤ Λ * r + r := by omega
        _ = _ := by ring) hsep
    (fun k => Real.sqrt_le_sqrt (p.anti ((Nat.div_le_self _ _).trans (hd k).2)))
    (fun k => p.envelope_anti hρ (hd k).1 (hd k).2) hXY (by simp) (by simpa using hn)
  refine hfin.trans ?_
  have hP : 0 ≤ ∏ k ∈ X ∪ Y, envelope i j ν ρ (d k) :=
    Finset.prod_nonneg fun k _ => (p.envelope_pos (hd k).1).le
  rw [Finset.empty_union,Finset.prod_const,div_eq_mul_inv,mul_pow]
  calc _ = C * W ^ Q.card * (∏ k ∈ X ∪ Y, envelope i j ν ρ (d k)) * G⁻¹ ^ Q.card := by ring
    _ ≤ _ := by
        have : W ^ Q.card ≤ W ^ n := pow_le_pow_right₀ hW (by omega)
        gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
