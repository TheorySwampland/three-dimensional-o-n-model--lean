module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Count
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Trial

/-! The vacuum readings of rescaled marks with separated supports are bounded along long records. Every sign pattern is a separated word of double labels, and the total weight of a mark is of the order of the inverse amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic (Label norm)
open Harmonic.Scale (Control Restricted Gap)
open Harmonic.Spatial (point)
open Long.Profile (Selected)
open Qualification (amplitude amplitude_pos)
open Sector (residual)
open Probe (doubled)
open scoped Topology
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {η C t M : ℝ} {n L : ℕ}
  {ψ : J → Point 2 → ℝ} {a : Point 2 → ℝ}

/-- Profiles whose supports keep a fixed positive distance from each other. -/
def Apart (ψ : J → Point 2 → ℝ) (t : ℝ) : Prop :=
  ∀ j k, j ≠ k → ∀ X Y, ψ j X ≠ 0 → ψ k Y ≠ 0 → t ≤ dist X Y

omit [Fintype J] [DecidableEq J] in
theorem Apart.gap (h : Apart ψ t) (S : Finset J) {x : J → Site}
    (hx : ∀ j ∈ S, ψ j (point n (x j)) ≠ 0) : Gap (fun j : ↥S => x j) (t*(2:ℝ)^n) := by
  intro i j hij
  have hd := h i.val j.val (fun he => hij (Subtype.ext he)) _ _ (hx _ i.property) (hx _ j.property)
  rwa [Harmonic.Spatial.point_dist,le_div_iff₀ (by positivity)] at hd

/-- The total weight of a rescaled profile. -/
theorem weight_sum {U : ℝ} (ha : Bump a M L) (hU : 0 < U) :
    ∑ x : ↥Λ, a (point n x.val)/U ≤ M*(2*(L:ℝ)+1)^3 * ((2:ℝ)^n)^3 / U := by
  classical
  have hM := ha.scale_nonneg
  let S := box (L*2^n)
  have h₁ : ∑ x : ↥Λ, a (point n x.val)/U = ∑ x ∈ Λ, a (point n x)/U :=
    Finset.sum_coe_sort Λ fun x => a (point n x)/U
  have hz (x : Site) (hx : x ∉ S) : a (point n x)/U = 0 := by
    by_contra hn
    have h := ha.support _ (fun h0 => hn (by rw [h0,zero_div]))
    rw [Harmonic.Volume.snap_norm,div_le_iff₀ (by positivity)] at h
    exact hx (Critical.mem_box_norm.mpr (h.trans_eq (by push_cast; rfl)))
  have h₂ : ∑ x ∈ Λ, a (point n x)/U ≤ ∑ x ∈ S, a (point n x)/U := by
    rw [← Finset.sum_filter_add_sum_filter_not Λ (· ∈ S),
      Finset.sum_eq_zero (s := Λ.filter (· ∉ S)) fun x hx => hz x (Finset.mem_filter.mp hx).2,add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2)
      fun x _ _ => div_nonneg (ha.nonneg _) hU.le
  have h₃ : ∑ x ∈ S, a (point n x)/U ≤ (S.card:ℝ)*(M/U) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x _ => div_le_div_of_nonneg_right (ha.upper _) hU.le
  have h₄ : (S.card:ℝ) ≤ (2*(L:ℝ)+1)^3*((2:ℝ)^n)^3 := by
    have hn : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card,← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hn]) 3
  rw [h₁]
  refine (h₂.trans h₃).trans ((mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_eq (by ring))

omit [Fintype J] [Fintype I] in
theorem doubled_counts (Y : J → I) {S U : Finset J} (h : U ⊆ S) :
    pos (fun j : ↥S => if j.val ∈ U then Label.doublePlus else Label.doubleMinus) (fun j => Y j) =
      doubled Y U ∧
    neg (fun j : ↥S => if j.val ∈ U then Label.doublePlus else Label.doubleMinus) (fun j => Y j) =
      doubled Y (S \ U) := by
  have hd (x : I) : (2:ℕ) • (Pi.single x 1 : I → ℕ) = Occupation.double x := two_nsmul _
  constructor
  · rw [pos,Finset.sum_coe_sort S (fun j => up (if j ∈ U then Label.doublePlus else Label.doubleMinus) • Pi.single (Y j) 1),
      doubled,← Finset.sum_subset h fun j _ hj => by rw [ite_eq_right hj]; exact zero_nsmul _]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left hj]; exact hd _
  · rw [neg,Finset.sum_coe_sort S (fun j => down (if j ∈ U then Label.doublePlus else Label.doubleMinus) • Pi.single (Y j) 1),
      doubled,← Finset.sum_subset Finset.sdiff_subset fun j hS hj => by
        rw [Finset.mem_sdiff,not_and,not_not] at hj
        rw [ite_eq_left (hj hS)]; exact zero_nsmul _]
    exact Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_right (Finset.mem_sdiff.mp hj).2]; exact hd _

/-- A common bound for the vacuum readings on the prescribed radii. -/
theorem vacuum_bound_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hc : Restricted ν η C P) (hC : 0 < C)
    (ht : 0 < t) (ht' : t ≤ 1) (hψ : ∀ j, Bump (ψ j) M L) (hA : Apart ψ t) (S : Finset J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, P n → ∀ Λ : Finset Site, Nonempty ↥Λ →
      Panel.background (freeGraph betaChi_pos.le Λ) (fun j => inside Λ (mark ν n (ψ j))) S 1 ≤ K := by
  obtain ⟨K,hK,h⟩ := separated_le_on hν hc hC ht ht' ↥S
  by_cases hS : S.Nonempty
  swap
  · refine ⟨1,zero_le_one,.of_forall fun n _ Λ _ => ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hS,Panel.background_empty]
  have hM := (hψ hS.choose).scale_nonneg
  refine ⟨K*(M*(2*(L:ℝ)+1)^3)^S.card,by positivity,?_⟩
  filter_upwards [h] with n hn hs Λ hΛ
  let g := freeGraph betaChi_pos.le Λ
  let W (j : J) := inside Λ (mark ν n (ψ j))
  have hA' := amplitude_pos hν (2^n)
  have hW : 0 ≤ W := fun j x => mark_nonneg hν (hψ j) x.val
  have hY (Y : J → ↥Λ) (hp : (∏ j, Panel.weight W S j (Y j)) ≠ 0) :
      Probe.harmonic g Y S 1 ≤ K*amplitude ν (2^n)^S.card := by
    have hj (j : J) (hj : j ∈ S) : ψ j (point n (Y j).val) ≠ 0 := by
      have := Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ j)
      rw [Panel.weight,ite_eq_left hj] at this
      exact fun h0 => this (by change ψ j (point n (Y j).val)/_ = 0; rw [h0,zero_div])
    have hG := hA.gap S (x := fun j => (Y j).val) hj
    unfold Probe.harmonic Probe.signs
    rw [div_le_iff₀ (by positivity)]
    refine (Finset.sum_le_card_nsmul _ _ (K*amplitude ν (2^n)^S.card) fun U hU => ?_).trans_eq ?_
    · obtain ⟨h₁,h₂⟩ := doubled_counts Y (Finset.mem_powerset.mp hU)
      rw [zero_add,zero_add,← h₁,← h₂]
      refine ((word_le hν _ _).trans (hn hs _ hG _)).trans_eq ?_
      congr 1
      rw [Harmonic.norm,Harmonic.scale]
      rw [Finset.prod_congr rfl fun j _ => show Label.unit _ (amplitude ν (2^n)) _ = amplitude ν (2^n) by split <;> rfl,
        Finset.prod_const,Finset.card_univ,Fintype.card_coe]
    · rw [Finset.card_powerset,nsmul_eq_mul]
      push_cast
      ring
  have hw (j : J) : ∑ x : ↥Λ, Panel.weight W S j x ≤ if j ∈ S then M*(2*(L:ℝ)+1)^3/amplitude ν (2^n) else 1 := by
    unfold Panel.weight
    split
    · refine (weight_sum (hψ j) (markUnit_pos hν n)).trans_eq ?_
      rw [markUnit]
      field_simp
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  calc Panel.background g W S 1 ≤ ∑ Y : J → ↥Λ, (∏ j, Panel.weight W S j (Y j)) * (K*amplitude ν (2^n)^S.card) := by
        refine Finset.sum_le_sum fun Y _ => ?_
        by_cases hp : (∏ j, Panel.weight W S j (Y j)) = 0
        · rw [hp,zero_mul,zero_mul]
        · exact mul_le_mul_of_nonneg_left (hY Y hp) (Finset.prod_nonneg fun j _ => Panel.weight_nonneg hW S j _)
    _ = (∏ j, ∑ x, Panel.weight W S j x) * (K*amplitude ν (2^n)^S.card) := by
        rw [← Finset.sum_mul,← Fintype.prod_sum fun j => Panel.weight W S j]
    _ ≤ (∏ j, if j ∈ S then M*(2*(L:ℝ)+1)^3/amplitude ν (2^n) else 1) * (K*amplitude ν (2^n)^S.card) := by
        refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun x _ =>
          Panel.weight_nonneg hW S j x) fun j _ => hw j) (by positivity)
    _ = K*(M*(2*(L:ℝ)+1)^3)^S.card := by
        rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const,div_pow]
        field_simp

/-- All vacuum readings of separated marks have one bound per set of marks. -/
theorem vacuum_bound (hν : IsFreeBoundaryState betaChi ν) (hc : Control ν η C) (hC : 0 < C)
    (ht : 0 < t) (ht' : t ≤ 1) (hψ : ∀ j, Bump (ψ j) M L) (hA : Apart ψ t) (S : Finset J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, Selected ν η n → ∀ Λ : Finset Site, Nonempty ↥Λ →
      Panel.background (freeGraph betaChi_pos.le Λ) (fun j => inside Λ (mark ν n (ψ j))) S 1 ≤ K :=
  vacuum_bound_on (P := Selected ν η) hν hc hC ht ht' hψ hA S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
