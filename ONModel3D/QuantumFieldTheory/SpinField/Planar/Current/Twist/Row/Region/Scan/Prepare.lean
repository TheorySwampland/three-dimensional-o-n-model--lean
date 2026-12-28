module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Record.Speed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Relative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Record

/-! Prepare one set of ordinary records for a sequence of terminal
intervals. A bounded number of discarded boundary indices has
negligible density with respect to each interval's own length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Long.Profile (Selected)
open Retain.Record (Prepared)
open IntegerCharge.Growth.History (count)
open Scaling.Thermal.Length (relative X)
open Scaling.Thermal.Length.Marked.Transfer (axial)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Sparse (critical)
open scoped Classical

variable {l : ℕ} {δ η C a α ρ A : ℝ} {S : Run l δ η C}
local notation "ν" => XY.freeState betaChi

theorem margin {E : Set ℕ} {L M : ℕ} (ha : 0 < a)
    (h : ∀ᶠ r : ℕ in atTop, ∀ v ∈ E, L ≤ v → v+M ≤ S.last r →
      S.last r-S.size a r ≤ v → False) : Rare S a E := by
  intro ζ hζ
  have ht := (tendsto_natCast_atTop_atTop.comp (S.long ha)).const_mul_atTop hζ
  filter_upwards [h,ht.eventually_ge_atTop (↑(L+M:ℕ):ℝ)] with r hr hv
  let n := S.last r
  let N := S.size a r
  have hh : (Finset.Ico (n-N) n).filter (· ∈ E) ⊆ Finset.range L ∪ Finset.Ico (n-M) n := by
    intro v hu
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨h₀,h₁⟩ := Finset.mem_Ico.mp hi
    by_cases hl : v < L
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hl)
    have hx : ¬v+M ≤ n := fun h => hr v he (le_of_not_gt hl) h h₀
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,h₁⟩)
  refine (Nat.cast_le.mpr ((Finset.card_le_card hh).trans ((Finset.card_union_le _ _).trans
    ?_))).trans hv
  rw [Finset.card_range,Nat.card_Ico]
  omega

theorem previous (ha : 0 < a) (hα : 0 < α) (hA : 1 ≤ A)
    (h : Agreement S a α ((2:ℝ)^(1+α)) ρ A) :
    ∃ K > (0:ℝ), ∀ d : ℕ, 10 ≤ d → Rare S a
      {v | Selected ν α v ∧ Selected ν α (v-d) ∧
        ¬ relative betaChi (v-d) ≤ K * relative betaChi v} := by
  obtain ⟨c,hc,hu⟩ := axial (B := (2:ℝ)^(1+α)) hα (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  have hp := pointDecayConstant_pos
  refine ⟨pointDecayConstant * A / c,by positivity,fun d hd => ?_⟩
  obtain ⟨L,hL⟩ := h d hd
  refine margin (L := max N L+d) (M := L) ha ?_
  filter_upwards [hL] with r hs v hv h₀ h₁ h₂
  obtain ⟨hj,hi,hn⟩ := hv
  have hm : max N L ≤ v-d := by omega
  have hi' := Sparse.at_selected hα hi
  have hw := hs (v-d) v (by omega) ((le_max_right ..).trans hm) h₁ h₂ hi'
    (Sparse.at_selected hα hj)
  exact hn (Sparse.normalize (β := critical) (i := v-d) (j := v) hc
    (hN _ ((le_max_left ..).trans hm) critical hi') hA hw)

theorem missing {K : ℝ} (ha : 0 < a)
    (h : ∀ d : ℕ, 10 ≤ d → Rare S a {v | Selected ν α v ∧ Selected ν α (v-d) ∧
      ¬relative betaChi (v-d) ≤ K * relative betaChi v}) (k : ℕ) :
    Rare S a {v | Selected ν α v ∧ ¬ ∃ i : ℕ, i+k ≤ v ∧ Selected ν α i ∧
      relative betaChi i ≤ K * relative betaChi v} := by
  let E := {v | Selected ν α v ∧ ¬ ∃ i : ℕ, i+k ≤ v ∧ Selected ν α i ∧
    relative betaChi i ≤ K * relative betaChi v}
  let m := max 10 k
  let B (q : ℕ) := {v | ∃ d ≤ q, Selected ν α v ∧ Selected ν α (v-(m+d)) ∧
    ¬relative betaChi (v-(m+d)) ≤ K * relative betaChi v}
  have hm : 10 ≤ m := le_max_left ..
  have hk : k ≤ m := le_max_right ..
  have hb (q : ℕ) : Rare S a (B q) := by
    induction q with
    | zero => simpa [B] using h m hm
    | succ q ih =>
      refine (ih.union (h (m+(q+1)) (by omega))).sub ?_
      rintro v ⟨d,hd,hv⟩
      rcases hd.eq_or_lt with rfl|hlt
      · exact Or.inr hv
      exact Or.inl ⟨d,by omega,hv⟩
  intro ζ hζ
  obtain ⟨J,hJ⟩ := exists_nat_gt (4/ζ)
  have hJ' : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  have hj := (div_lt_iff₀' hζ).mp hJ
  let F := E \ B (J*m)
  have hs : ∀ u ∈ F, ∀ v ∈ F, u+m ≤ v → v ≤ u+J*m → False := by
    rintro u ⟨hu,_⟩ v ⟨hv,hv'⟩ hi hi'
    apply hv'
    refine ⟨v-u-m,by omega,hv.1,?_⟩
    rw [show v-(m+(v-u-m))=u by omega]
    exact ⟨hu.1,fun hh => hv.2 ⟨u,by omega,hu.1,hh⟩⟩
  have hsub : E ⊆ F ∪ B (J*m) := fun _ hv => or_iff_not_imp_right.mpr fun hn => ⟨hv,hn⟩
  filter_upwards [hb (J*m) _ (half_pos hζ),(S.long ha).eventually_ge_atTop (J*m)] with r hh hN
  let n := S.last r
  let N := S.size a r
  have hc : (count F (n-N) n:ℝ) * J ≤ (N:ℝ) + ((J*m:ℕ):ℝ) := by
    exact_mod_cast Retain.Record.packing F m J n N hs
  have hu : (count F (n-N) n:ℝ) ≤ ζ/2 * N := by
    apply le_of_mul_le_mul_right _ hJ'
    have he : (↑(J*m:ℕ):ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith only [hc,he,mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg (α := ℝ) N)]
  have ht := (IntegerCharge.Growth.History.count_mono hsub (n-N) n).trans
    (IntegerCharge.Growth.History.count_union _ _ _ _)
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add hu hh).trans_eq (by unfold N; ring)


open NonGaussian.Budget (IsRecord dyadicLog)

theorem prepare (S : Run l δ η C) (hl : 4 ≤ l) (hδ : 0 < δ) (hη : δ ≤ η)
    (hC : 1 ≤ C) (ha : 0 < a) (ha' : a ≤ 1) (hgap : 12*a ≤ δ)
    (hα : 0 < α) (hα' : α < 1/8) :
    ∃ P : ℕ → Prop, Prepared ν α P ∧
      Rare S a {v | IsRecord (dyadicLog (X betaChi)) (1+α) v ∧ ¬P v} := by
  let σ := 3-α/2
  have hσ : 3-α < σ := by unfold σ; linarith only [hα]
  have hσ₀ : 3/2 < σ := by linarith only [hσ,hα']
  have hσ' : σ < 3 := by unfold σ; linarith only [hα]
  have hc (H : ℝ) (hH : 0 < H) :=
    compare S hl hδ hη hC ha ha' hgap hα hα' hH hσ hσ'
  have hq (H : ℝ) (hH : 0 < H) (ε : ℝ) (hε : 0 < ε) : Rare S a (Sparse.bad α H ε) := by
    obtain ⟨_,hA,h⟩ := hc _ hH
    exact h.rare ha hα hH hε hσ₀ hσ' hA
  obtain ⟨_,hA,h⟩ := hc ((2:ℝ)^(1+α)) (by positivity)
  obtain ⟨K,hK,hk⟩ := previous ha hα hA h
  obtain ⟨R,hR,hr,hbad⟩ := quiet ha hα hq
  obtain ⟨Q,hQ,hq'⟩ := avoid _ (missing ha hk)
  refine ⟨fun v => R v ∧ Q v,⟨fun v hv => hR v hv.1,?_,K,hK,?_⟩,
    (hbad.union hQ).sub ?_⟩
  · intro j k hk ε hε
    exact (hr j k hk ε hε).mono fun v hv h => hv h.1
  · intro k
    filter_upwards [hq' k] with v hv hp
    exact not_not.mp fun hn => hv hp.2 ⟨hR _ hp.1,hn⟩
  rintro v ⟨hv,hv'⟩
  by_cases h₁ : R v
  · exact Or.inr fun h₂ => hv' ⟨h₁,h₂⟩
  exact Or.inl ⟨hv,h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan
