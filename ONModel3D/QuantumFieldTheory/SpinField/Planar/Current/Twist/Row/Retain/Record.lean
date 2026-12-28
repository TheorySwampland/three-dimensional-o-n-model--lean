module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Record.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Quiet

/-! In each long final interval, all but a negligible set of records
have a previous comparable record at least a prescribed distance back.
A single diagonal choice works for every fixed distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Record

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Long.Profile (Selected)
open IntegerCharge.Growth.History (count count_mono count_union)
open Scaling.Thermal.Length (relative)
open Region.Sparse (Rare QuietInput Compared)
open scoped Classical

variable {l : ℕ} {δ a α ρ C : ℝ}
local notation "ν" => XY.freeState betaChi

/-- Translate the isolated records by the offsets 0,k,...,(J-1)k.
The translates do not overlap and stay in a slightly larger interval. -/
private theorem packing (A : Set ℕ) (k J n N : ℕ)
    (hs : ∀ u ∈ A, ∀ v ∈ A, u+k ≤ v → v ≤ u+J*k → False) :
    count A (n-N) n * J ≤ N + J*k := by
  let T := (Finset.Ico (n-N) n).filter (· ∈ A)
  have gap {u v t r : ℕ} (hu : u ∈ A) (hv : v ∈ A) (hlt : t < r) (hr : r < J)
      (he : u+t*k = v+r*k) : False := by
    have hi : t*k+k ≤ r*k := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt)
    have hj := Nat.mul_le_mul_right k hr.le
    exact hs v hv u hu (by omega) (by omega)
  have hc : (T ×ˢ Finset.range J).card ≤ (Finset.Ico (n-N) (n+J*k)).card := by
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2*k) ?_ ?_
    · rintro ⟨v,t⟩ hp
      obtain ⟨hv,ht⟩ := Finset.mem_product.mp hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1
      have hi : t*k ≤ J*k := Nat.mul_le_mul_right k (Finset.mem_range.mp ht).le
      exact Finset.mem_Ico.mpr (show n-N ≤ v+t*k ∧ v+t*k < n+J*k by omega)
    rintro ⟨u,t⟩ hp ⟨v,r⟩ hq he
    obtain ⟨hu,ht⟩ := Finset.mem_product.mp hp
    obtain ⟨hv,hr⟩ := Finset.mem_product.mp hq
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    change u+t*k = v+r*k at he
    rcases lt_trichotomy t r with h|rfl|h
    · exact (gap hu' hv' h (Finset.mem_range.mp hr) he).elim
    · exact Prod.ext (Nat.add_right_cancel he) rfl
    exact (gap hv' hu' h (Finset.mem_range.mp ht) he.symm).elim
  rw [Finset.card_product,Finset.card_range,Nat.card_Ico] at hc
  exact hc.trans (by omega)

private def missing (α C : ℝ) (k : ℕ) : Set ℕ :=
  {v | Selected ν α v ∧ ¬ ∃ i : ℕ, i+k ≤ v ∧ Selected ν α i ∧
    relative betaChi i ≤ C * relative betaChi v}

private theorem missing_rare (ha : 0 < a)
    (h : ∀ d : ℕ, 10 ≤ d → Rare l δ a {v | Selected ν α v ∧ Selected ν α (v-d) ∧
      ¬ relative betaChi (v-d) ≤ C * relative betaChi v}) (k : ℕ) :
    Rare l δ a (missing α C k) := by
  let K := max 10 k
  let B (q : ℕ) := {v | ∃ d ≤ q, Selected ν α v ∧ Selected ν α (v-(K+d)) ∧
    ¬ relative betaChi (v-(K+d)) ≤ C * relative betaChi v}
  have h₁ : 10 ≤ K := le_max_left ..
  have h₂ : k ≤ K := le_max_right ..
  have hb (q : ℕ) : Rare l δ a (B q) := by
    induction q with
    | zero => simpa [B] using h K h₁
    | succ q ih =>
      refine Segment.rare_subset (Segment.rare_union ih (h (K+(q+1)) (by omega))) ?_
      rintro v ⟨d,hd,hv⟩
      rcases hd.eq_or_lt with rfl|hlt
      · exact Or.inr hv
      exact Or.inl ⟨d,by omega,hv⟩
  intro ζ hζ
  obtain ⟨J,hJ⟩ := exists_nat_gt (4/ζ)
  have hJ' : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  have hj := (div_lt_iff₀' hζ).mp hJ
  let A := missing α C k \ B (J*K)
  have hs : ∀ u ∈ A, ∀ v ∈ A, u+K ≤ v → v ≤ u+J*K → False := by
    rintro u ⟨hu,_⟩ v ⟨hv,hv'⟩ hi hi'
    apply hv'
    refine ⟨v-u-K,by omega,hv.1,?_⟩
    rw [show v - (K + (v-u-K)) = u by omega]
    exact ⟨hu.1,fun hh => hv.2 ⟨u,by omega,hu.1,hh⟩⟩
  have hsub : missing α C k ⊆ A ∪ B (J*K) := by
    intro v hv
    exact or_iff_not_imp_right.mpr fun hn => ⟨hv,hn⟩
  filter_upwards [hb (J*K) _ (half_pos hζ),
    (Segment.span_top ha).eventually_ge_atTop ((J*K:ℕ):ℝ)] with s hbad hN hr
  let n := Nat.log 2 s
  let N := ⌊a * (n:ℝ)⌋₊
  have hc : (count A (n-N) n:ℝ) * J ≤ (N:ℝ) + ((J*K:ℕ):ℝ) := by
    exact_mod_cast packing A K J n N hs
  have hu : (count A (n-N) n:ℝ) ≤ ζ/2 * N := by
    apply le_of_mul_le_mul_right _ hJ'
    change ((J*K:ℕ):ℝ) ≤ (N:ℝ) at hN
    linarith only [hc,hN,mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg (α := ℝ) N)]
  have ht := (count_mono hsub (n-N) n).trans (count_union _ _ _ _)
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add hu (hbad hr)).trans_eq (by ring)

theorem prepare (ha : 0 < a) (hα : 0 < α) (hC : 1 ≤ C)
    (hq : QuietInput l δ a α) (h : Compared l δ a α ((2:ℝ)^(1+α)) ρ C) :
    ∃ P : ℕ → Prop, Prepared ν α P ∧ Rare l δ a {v | Selected ν α v ∧ ¬ P v} := by
  obtain ⟨K,hK,hk⟩ := Region.Sparse.relative ha hα hC h
  obtain ⟨R,hR,hr,hbad⟩ := Segment.quiet ha hα hq
  obtain ⟨Q,hQ,hq'⟩ := Segment.avoid _ (missing_rare ha hk)
  refine ⟨fun v => R v ∧ Q v,⟨fun v hv => hR v hv.1,?_,K,hK,?_⟩,
    Segment.rare_subset (Segment.rare_union hbad hQ) ?_⟩
  · intro j k hk ε hε
    exact (hr j k hk ε hε).mono fun v hv h => hv h.1
  · intro k
    filter_upwards [hq' k] with v hv hp
    exact not_not.mp fun hn => hv hp.2 ⟨hR _ hp.1,hn⟩
  rintro v ⟨hv,hv'⟩
  by_cases h₁ : R v
  · exact Or.inr fun h₂ => hv' ⟨h₁,h₂⟩
  exact Or.inl ⟨hv,h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Record
