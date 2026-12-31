module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Rapid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential precision on sparse moving cylinders suffices for the microscopic deletion argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Real (exp log)
open Finset

variable {A : Type} [Fintype A] {p k n L : ℕ} {c : ℝ}

/-- Fixed-order data on up to p sites. Their mutual distances are not restricted.
The same weight coefficient is used as the limit at every site. -/
structure Precision (X : ℕ → Removal A) (W : Series A) (v : ℕ → A → ℝ) : Prop where
  size : ∀ p k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 8*n ≤ m →
    (∀ r ≤ k, ∀ {f : Test A}, Fits (window n) p r f → |(X m).read ∅ r f| ≤ exp (ε*m)) ∧
    ∀ x ∈ window n, ∀ j : ℕ, 0 < j → j ≤ k → ∀ u, |(X m).weight x j u| ≤ exp (ε*m)
  close : ∀ p k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 8*n ≤ m →
    (∀ r ≤ k, ∀ {f : Test A}, Fits (window n) p r f →
      |(X m).read ∅ r f - W r f| ≤ exp (-c*m)) ∧
    ∀ x ∈ window n, ∀ j : ℕ, 0 < j → j ≤ k → ∀ u, |(X m).weight x j u - v j u| ≤ exp (-c*m)

theorem shift_window {a : Site} (ha : a ∈ window n) :
    StatisticalMechanics.move a (window n) ⊆ window (n+1) := by
  refine Reflect.inside_move ?_
  have he : radius (n+1) = radius n * 2 := pow_succ ..
  rw [he,Nat.cast_mul,Nat.cast_ofNat]
  exact (add_le_add (Critical.mem_box_norm.mp ha) le_rfl).trans_eq (by ring)

theorem window_succ (n : ℕ) : window n ⊆ window (n+1) :=
  Critical.Cut.box_subset (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))

omit [Fintype A] in
theorem Fits.move {a : Site} {f : Test A} (hf : Fits (window n) p k f) (ha : a ∈ window n) :
    Fits (window (n+1)) p k (f ∘ Reference.shift a) := by
  obtain ⟨S,hs,hp,hr⟩ := hf
  exact ⟨_,(map_subset_map.mpr hs).trans (shift_window ha),
    by simpa only [StatisticalMechanics.move,card_map] using hp,hr.shift a⟩

omit [Fintype A] in
theorem Fits.extend {f : Test A} (hf : Fits (window n) p k f) : Fits (window (n+1)) p k f := by
  obtain ⟨S,hs,hp,hr⟩ := hf
  exact ⟨S,hs.trans (window_succ _),hp,hr⟩

theorem radius_eq (n : ℕ) : (radius n:ℝ) = exp (n*log 2) := by
  rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<2),radius,Nat.cast_pow,Nat.cast_ofNat]

private theorem select (hc : 0 < c) (k : ℕ) :
    ∃ L : ℕ, 16 ≤ L ∧ ∀ n : ℕ, exp (-c * (↑(L*n):ℝ)) ≤ tolerance k n := by
  obtain ⟨L,hL,hL'⟩ := ((eventually_ge_atTop 16).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc |>.eventually_ge_atTop
      (((4*k+1:ℕ):ℝ)*log 2))).exists
  refine ⟨L,hL,fun n => ?_⟩
  rw [tolerance,radius_eq,← Real.exp_natCast_mul,← Real.exp_neg,Real.exp_le_exp,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hL' (Nat.cast_nonneg (α := ℝ) n)]

theorem rate_top (hL : 16 ≤ L) : Tendsto (fun n : ℕ => L*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by omega : 0 < L)) tendsto_id

theorem Precision.fast {X : ℕ → Removal A} {W : Series A} {v : ℕ → A → ℝ}
    (h : Precision X W v) : Fast X W := by
  intro p k a
  obtain ⟨c,hc,he⟩ := h.close p k
  obtain ⟨L,hL,hl⟩ := select hc k
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hε := div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) hL'
  refine ⟨L,hL,?_⟩
  filter_upwards [(rate_top hL).eventually he,(rate_top hL).eventually (h.size p k _ hε),
    window_contains {a},eventually_ge_atTop 1] with n hn hb ha hn'
  have ha' : a ∈ window n := ha (mem_singleton_self _)
  have hp : 8*(n+1) ≤ L*n := by nlinarith
  obtain ⟨h₀,hv⟩ := hn (n+1) hp
  obtain ⟨hb₀,hb₁⟩ := hb (n+1) hp
  have hr : exp (log 2 / L * (↑(L*n):ℝ)) = (radius n:ℝ) := by
    rw [radius_eq,Nat.cast_mul]
    congr 1
    field_simp
  rw [hr] at hb₀ hb₁
  refine ⟨radius_one _,by unfold tolerance; positivity,fun r hr f hf => hb₀ r hr hf.extend,
    fun r hr f hf => (h₀ r hr hf.extend).trans (hl n),
    fun r hr f hf => (h₀ r hr (hf.move ha')).trans (hl n),?_⟩
  intro x hx j hj hj' u
  have hy := shift_window ha' ((StatisticalMechanics.mem_move a x).mpr hx)
  have hx' := window_succ _ hx
  refine ⟨hb₁ _ hy _ hj hj' u,hb₁ _ hx' _ hj hj' u,?_⟩
  rw [two_mul]
  exact (abs_sub_le _ (v j u) _).trans
    (add_le_add ((hv _ hy _ hj hj' u).trans (hl n))
      ((abs_sub_comm ..).trans_le ((hv _ hx' _ hj hj' u).trans (hl n))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
