module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Side
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A bounded set beside the layer after a dense record

The set is almost independent of the whole layer once the record is dense
in a large cube. Both sides of the layer are treated by one sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Displacement (Centered.translated_cmi)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem norm_lift {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) : ‖lift' σ k‖ = k := by
  rw [lift',Pi.norm_single,Int.norm_eq_abs]
  rcases hσ with rfl|rfl <;> simp

theorem move_flat {σ : ℤ} {k : ℕ} {P : Finset Site} (hP : Flat P) {x : Site}
    (hx : x ∈ move (-lift' σ k) P) : x 0 = -(σ*k) := by
  have h := hP _ (move_mem.mp hx)
  rw [sub_neg_eq_add,Pi.add_apply,lift',Pi.single_eq_same] at h
  linarith only [h]

private theorem total (hν : IsFreeBoundaryState betaChi ν) (K : ℝ) {h : ℝ} (hK : 0 < K)
    (hh : 0 < h) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ P S : Finset Site, Flat P →
      (∀ x ∈ S, ‖x‖ ≤ K*r ∧ h*r ≤ |(x 0 : ℝ)|) → Layer.cmi ν ∅ S P ≤ C := by
  obtain ⟨C₁,hC₁,h₁⟩ := planar_bound hν (K := 3*K) hh
  obtain ⟨C₂,hC₂,h₂⟩ := ball_bound hν hK
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [h₁,h₂] with r h₁ h₂
  intro P S hP hS
  let A := P.filter fun x => ‖x‖ ≤ 3*K*r
  let B := P.filter fun x => ¬ ‖x‖ ≤ 3*K*r
  have hA : Flat A := fun x hx => hP x (Finset.mem_filter.mp hx).1
  have he : P = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
  rw [he,following,Finset.empty_union]
  refine add_le_add ?_ ?_
  · rw [swap]
    refine h₁ ∅ A S (by simp [Flat]) hA (fun x hx => (Finset.mem_filter.mp hx).2) fun x hx y hy => ?_
    have h := coordinate_le x y 0
    rw [hA x hx,Int.cast_zero,zero_sub,abs_neg] at h
    exact (hS y hy).2.trans h
  exact h₂ A S B hA (fun x hx => (hS x hx).1) fun y hy =>
    (not_le.mp (Finset.mem_filter.mp hy).2).le

theorem side (hν : IsFreeBoundaryState betaChi ν) (K : ℝ) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ᶠ r : ℝ in atTop, ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∀ J P R : Finset Site, Flat J → Flat P → ((missing J 0 ⌈N*r⌉₊).card : ℝ) ≤ η * r^2 →
        (∀ x ∈ R, ‖x‖ ≤ K*r ∧ h*r ≤ σ * (x 0 : ℝ)) → Layer.cmi ν J R P ≤ ε := by
  let K₁ := max K 1
  have hK₁ : 0 < K₁ := lt_max_of_lt_right one_pos
  let K₂ := K₁ + 1
  have hK₂ : 0 < K₂ := by unfold K₂; positivity
  obtain ⟨C,hC,hc⟩ := total hν K₂ hK₂ (half_pos hh)
  let m := ⌈C/(ε/3)⌉₊ + 1
  have hm : (0:ℝ) < m := by unfold m; positivity
  have hCm : C ≤ ε/3*m := by
    have h₁ := (div_le_iff₀ (show 0 < ε/3 by positivity)).mp (Nat.le_ceil (C/(ε/3)))
    unfold m
    push_cast
    linarith only [h₁,hε]
  obtain ⟨q,hq⟩ := corner hν (ε/3) (by positivity)
  let K₃ := K₂ + h
  have hK₃ : 0 < K₃ := by unfold K₃; positivity
  let M := q*(K₃+1)
  let d := h/(4*m)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨η,N,hη,ho⟩ := opposite hν (max K₂ (M+h)) hd (show 0 < ε/3 by positivity)
  refine ⟨η,N,hη,?_⟩
  have hn : Tendsto (fun r : ℝ => ⌈K₃*r⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hK₃)
  filter_upwards [hc,hn.eventually hq,ho,eventually_ge_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop hd).eventually_ge_atTop 1] with r hc hq ho h₁ hdr
  intro σ hσ J P R hJ hP hj hR
  have h₀ : 0 < r := zero_lt_one.trans_le h₁
  have hhr : 0 < h*r := by positivity
  let k := ⌊2*d*r⌋₊
  have hk : (k:ℝ) ≤ 2*d*r := Nat.floor_le (by positivity)
  have hk' : d*r ≤ k := by
    have h₂ := (Nat.lt_floor_add_one (2*d*r)).le
    have h₃ : 1 ≤ d*r := hdr
    linarith only [h₂,h₃]
  have hdm : m*(2*d*r) = h/2*r := by
    unfold d
    field_simp
    ring
  have hmk : (m:ℝ)*k ≤ h/2*r := (mul_le_mul_of_nonneg_left hk hm.le).trans_eq hdm
  have hkh : (k:ℝ) ≤ h*r := by
    have h₂ : (1:ℝ) ≤ m := by unfold m; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ⌈C/(ε/3)⌉₊]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) k)
    linarith only [h₃,hmk,hhr]
  let n := ⌈K₁*r⌉₊
  have hn' : (n:ℝ) ≤ K₂*r := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ K₁*r by positivity)).le
    unfold K₂
    linarith only [this,h₁]
  let S (j : ℕ) := above n σ (h/2*r + j*k)
  have hS {j : ℕ} {x : Site} (hx : x ∈ S j) : ‖x‖ ≤ K₂*r ∧ h/2*r ≤ σ * (x 0 : ℝ) := by
    obtain ⟨h₂,h₃⟩ := mem_above.mp hx
    have h₄ : (0:ℝ) ≤ j*k := by positivity
    exact ⟨h₂.trans hn',by linarith only [h₃,h₄]⟩
  have habs {x : Site} : (σ:ℝ) * x 0 ≤ |(x 0 : ℝ)| := by
    rcases hσ with rfl|rfl
    · simpa using le_abs_self (x 0 : ℝ)
    simpa using neg_le_abs (x 0 : ℝ)
  let F := J ∪ P
  have hF : Flat F := fun x hx => (Finset.mem_union.mp hx).elim (hJ x) (hP x)
  have disj {j : ℕ} {A : Finset Site} (hA : ∀ x ∈ A, (σ:ℝ) * x 0 ≤ 0) : Disjoint (S j) A :=
    Finset.disjoint_left.mpr fun x hx hy => by linarith only [(hS hx).2,hA x hy,hhr]
  have flat₀ {A : Finset Site} (hA : Flat A) : ∀ x ∈ A, (σ:ℝ) * x 0 ≤ 0 := fun x hx => by
    rw [hA x hx,Int.cast_zero,mul_zero]
  obtain ⟨j,hjm,hψ⟩ := one_small (fun j => Layer.cmi ν ∅ (S j) F) (m := m) (by unfold m; omega)
    (hc F (S 0) hF fun x hx => ⟨(hS hx).1,(hS hx).2.trans habs⟩)
    (cmi_nonneg hν (disj (flat₀ hF))) hCm
  have hRS : R ⊆ S j := fun x hx => by
    refine mem_above.mpr ⟨(hR x hx).1.trans ?_,le_trans ?_ (hR x hx).2⟩
    · exact (mul_le_mul_of_nonneg_right (le_max_left K 1) h₀.le).trans (Nat.le_ceil _)
    have h₂ := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ m by exact_mod_cast hjm.le)
      (Nat.cast_nonneg (α := ℝ) k)
    linarith only [h₂,hmk]
  let a := lift' σ k
  have ha : ‖a‖ = k := norm_lift hσ k
  let A := F.filter fun x => ‖x‖ ≤ M*r
  let B := F.filter fun x => ¬ ‖x‖ ≤ M*r
  have hAF : Flat A := fun x hx => hF x (Finset.mem_filter.mp hx).1
  have he : F = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
  let X := move (-a) A
  have hX {x : Site} (hx : x ∈ X) : ‖x‖ ≤ (M+h)*r ∧ (σ:ℝ) * x 0 = -k := by
    refine ⟨?_,?_⟩
    · have h₂ := (Finset.mem_filter.mp (move_mem.mp hx)).2
      rw [sub_neg_eq_add] at h₂
      have h₃ := norm_sub_le (x + a) a
      rw [add_sub_cancel_right,ha] at h₃
      linarith only [h₂,h₃,hkh]
    rw [move_flat hAF hx]
    push_cast
    rcases hσ with rfl|rfl <;> simp
  have hX₀ : ∀ x ∈ X, (σ:ℝ) * x 0 ≤ 0 := fun x hx => by
    rw [(hX hx).2]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have shifted : Layer.cmi ν ∅ (S (j+1)) F ≤ Layer.cmi ν ∅ (S j) X + ε/3 := by
    have h₂ : S (j+1) ⊆ move a (S j) := by
      have := above_shift (n := n) (k := k) hσ (show 0 ≤ h/2*r + j*k by positivity)
      unfold S a
      push_cast
      rwa [show h/2*r + ((j:ℝ)+1)*k = h/2*r + j*k + k by ring]
    have h₃ : Disjoint (move a (S j)) F := Finset.disjoint_left.mpr fun x hx hy => by
      obtain ⟨_,h₄⟩ := hS (move_mem.mp hx)
      have h₅ := hF x hy
      have h₆ : (x - a) 0 = -(σ*k) := by
        rw [Pi.sub_apply,h₅]
        simp [a,lift']
      rw [h₆] at h₄
      push_cast at h₄
      rcases hσ with rfl|rfl
      · push_cast at h₄
        linarith only [h₄,hhr,Nat.cast_nonneg (α := ℝ) k]
      push_cast at h₄
      linarith only [h₄,hhr,Nat.cast_nonneg (α := ℝ) k]
    have h₄ := Centered.translated_cmi hν a ∅ (S j) (move (-a) F)
    rw [move_back,show move a ∅ = ∅ from Finset.map_empty _] at h₄
    refine (widen hν h₂ (Finset.Subset.refl F) h₃).trans ?_
    rw [h₄,he,move_union,following,Finset.empty_union]
    refine add_le_add le_rfl ?_
    have h₅ := Centered.translated_cmi hν a X (S j) (move (-a) B)
    rw [move_back,move_back] at h₅
    rw [← h₅]
    have h₆ := (Nat.ceil_lt_add_one (show 0 ≤ K₃*r by positivity)).le
    refine hq 0 A _ B hAF (fun x hx => mem_cube.mpr ?_) (Finset.disjoint_left.mpr fun y hy hz => ?_)
    · rw [sub_zero]
      have h₇ := (hS (move_mem.mp hx)).1
      have h₈ := norm_add_le (x - a) a
      rw [sub_add_cancel,ha] at h₈
      refine le_trans ?_ (Nat.le_ceil _)
      unfold K₃
      linarith only [h₇,h₈,hkh]
    have h₇ := mem_cube.mp hz
    rw [sub_zero,Nat.cast_mul] at h₇
    have h₈ : (q:ℝ)*⌈K₃*r⌉₊ ≤ q*((K₃+1)*r) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₆,h₁]) (Nat.cast_nonneg _)
    refine (Finset.mem_filter.mp hy).2 (h₇.trans (h₈.trans_eq ?_))
    unfold M
    ring
  have h₂ := following ν ∅ (S j) J F
  rw [show J ∪ F = F from Finset.union_eq_right.mpr Finset.subset_union_left,Finset.empty_union] at h₂
  have h₃ := following ν ∅ (S j) J X
  rw [Finset.empty_union] at h₃
  have h₄ := widen (J := ∅) hν (Finset.Subset.refl (S j)) (Finset.subset_union_right : X ⊆ J ∪ X)
    (disj fun x hx => (Finset.mem_union.mp hx).elim (flat₀ hJ x) (hX₀ x))
  have h₅ : Layer.cmi ν J (S j) X ≤ ε/3 := by
    have g₁ {x : Site} (hx : x ∈ S j) : ‖x‖ ≤ max K₂ (M+h)*r ∧ d*r ≤ σ * (x 0 : ℝ) := by
      refine ⟨(hS hx).1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) h₀.le),le_trans ?_ (hS hx).2⟩
      have : (1:ℝ) ≤ m := by unfold m; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ⌈C/(ε/3)⌉₊]
      have h₆ := mul_le_mul_of_nonneg_right this (show 0 ≤ 2*d*r by positivity)
      have h₇ : 0 < d*r := by positivity
      linarith only [h₆,hdm,h₇]
    have g₂ {x : Site} (hx : x ∈ X) : ‖x‖ ≤ max K₂ (M+h)*r ∧ (σ:ℝ) * x 0 ≤ -(d*r) :=
      ⟨(hX hx).1.trans (mul_le_mul_of_nonneg_right (le_max_right ..) h₀.le),
        by rw [(hX hx).2]; linarith only [hk']⟩
    rcases hσ with rfl|rfl
    · simp only [Int.cast_one,one_mul] at g₁ g₂
      exact ho J (S j) X hJ hj (fun x hx => g₁ hx) fun x hx => g₂ hx
    rw [swap]
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul] at g₁ g₂
    exact ho J X (S j) hJ hj (fun x hx => ⟨(g₂ hx).1,by linarith only [(g₂ hx).2]⟩)
      fun x hx => ⟨(g₁ hx).1,by linarith only [(g₁ hx).2]⟩
  have h₆ := widen (J := J) hν hRS (Finset.subset_union_right : P ⊆ F) (disj (flat₀ hF))
  linarith only [h₂,h₃,h₄,h₅,h₆,hψ,shifted]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
