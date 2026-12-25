module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Positive
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Volume
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain.Moment
import Mathlib.Topology.Algebra.Monoid

/-! The open chain of the vector model at a boundary state,
large-charge/orderhit.md (3), (4) and non-gaussianity/twoplane/average.md.
Separated tables with an odd number of double labels control the first
moment, and the antisymmetric six-point sum by a power of the first moment.
Each estimate is proved on the dyadic tori and passes to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain

open Filter MeasureTheory
open scoped Topology
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The weighted tables with two ends in `D` and `m` double labels at
separated sites of `S`, one more positive than negative, are at most
`Z * (U * (R / l) ^ ρ) ^ m` when all distances are at least `l`. -/
structure Separated (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (m : ℕ) (ρ : ℝ)
    (S : Finset Site) (R : ℕ) (D : Finset (Site × Site)) (c : Site × Site → ℝ) (U Z : ℝ) : Prop where
  radius : 0 < R
  subset : S ⊆ box R
  nonneg : ∀ p, 0 ≤ c p
  scale : 0 < U
  factor : 0 < Z
  mass : ∑ p ∈ D, c p * table i j ν {p.1} {p.2} ≤ 1
  base : 1 ≤ Z * ((R:ℝ)^ρ * U)^m
  sep : ∀ l : ℕ, 1 ≤ l → l ≤ R → ∀ X Y : List Site, X.length + Y.length = m →
    Y.length + 1 = X.length → (∀ z ∈ X ++ Y, z ∈ S) →
    (X ++ Y).Pairwise (fun x y => (l:ℝ) ≤ dist x y) →
    ∑ p ∈ D, c p * table i j ν ↑(X ++ X) ↑(p.1 :: p.2 :: (Y ++ Y)) ≤
      Z * ((R:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m

/-- The first moment of the chain, up to a factor two. -/
def visits (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    (D : Finset (Site × Site)) (c : Site × Site → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ p ∈ D, c p * triple i j ν x p.1 p.2

/-- The antisymmetric six-point sum. -/
def reversal (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    (D : Finset (Site × Site)) (c : Site × Site → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, |∑ p ∈ D, c p *
    (table i j ν {p.1,x,x} {p.2,y,y} - table i j ν {p.2,x,x} {p.1,y,y})|

section Finite

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (hβ : 0 ≤ β) (π : Site →+ T)
  (S : Finset Site) (D : Finset (Site × Site)) {c : Site × Site → ℝ}

theorem integral_total (h : i ≠ j) (hc : ∀ p, 0 ≤ c p) :
    (∫ s, total S s ∂mixture hβ i j π D c) = visits i j (torusState N β π) S D c / 2 := by
  unfold total
  rw [integral_finsetSum _ fun x _ => (integrable_const (1:ℝ)).mono'
    (measurable_reading x).aestronglyMeasurable (Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (s x).2.1]; exact (s x).2.2),visits,Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => mixture_first hβ π D h hc x

theorem reversal_le (h : i ≠ j) (hc : ∀ p, 0 ≤ c p) :
    reversal i j (torusState N β π) S D c ≤ 4 * ∫ s, total S s ^ 2 ∂mixture hβ i j π D c := by
  have hi (x y : Site) : Integrable (fun s : Site → unitInterval => (s x : ℝ) * s y)
      (mixture hβ i j π D c) := (integrable_const (1:ℝ)).mono'
    ((measurable_reading x).mul (measurable_reading y)).aestronglyMeasurable
      (Eventually.of_forall fun s => pair_bound s x y)
  have he : (∫ s, total S s ^ 2 ∂mixture hβ i j π D c) =
      ∑ x ∈ S, ∑ y ∈ S, ∫ s, (s x : ℝ) * s y ∂mixture hβ i j π D c := by
    simp only [total,sq,Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
    exact Finset.sum_congr rfl fun x _ => integral_finsetSum _ fun y _ => hi x y
  rw [he,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => mixture_order hβ π D h hc x y

end Finite

section Limit

variable (hν : BoundaryState β ν) (S : Finset Site) (D : Finset (Site × Site)) (c : Site × Site → ℝ)
include hν

theorem visits_limit (i j : Fin N) :
    Tendsto (fun k => visits i j (torusState N β (dyadicProjection k)) S D c) atTop
      (𝓝 (visits i j ν S D c)) :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun p _ =>
    (table_limit hν i j _ _).const_mul (c p)

theorem reversal_limit (i j : Fin N) :
    Tendsto (fun k => reversal i j (torusState N β (dyadicProjection k)) S D c) atTop
      (𝓝 (reversal i j ν S D c)) :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => (tendsto_finsetSum _ fun p _ =>
    ((table_limit hν i j _ _).sub (table_limit hν i j _ _)).const_mul (c p)).abs

theorem signed_limit (i j : Fin N) (w : List Site) :
    Tendsto (fun k => signed i j (torusState N β (dyadicProjection k)) D c w) atTop
      (𝓝 (signed i j ν D c w)) :=
  tendsto_list_sum _ fun _ _ => tendsto_finsetSum _ fun p _ =>
    (table_limit hν i j _ _).const_mul (c p)

end Limit

variable {m R : ℕ} {ρ U Z : ℝ} {S : Finset Site} {D : Finset (Site × Site)} {c : Site × Site → ℝ}

/-- All choices of the signs satisfy the separated bound. -/
theorem Separated.signed_le (h : Separated i j ν m ρ S R D c U Z) (ho : Odd m) {l : ℕ}
    (hl : 1 ≤ l) (hr : l ≤ R) {w : List Site} (hw : w.length = m) (hS : ∀ z ∈ w, z ∈ S)
    (hp : w.Pairwise fun x y => (l:ℝ) ≤ dist x y) :
    signed i j ν D c w ≤ m.factorial * (Z * ((R:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m) := by
  have hn := List.sum_le_length_nsmul (w.permutations.map fun v => ∑ p ∈ D, c p *
    table i j ν (doubles (v.drop (w.length/2))) (ends p.1 p.2 (v.take (w.length/2))))
    (Z * ((R:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m) ?_
  · rw [List.length_map,List.length_permutations,hw,nsmul_eq_mul] at hn
    rwa [signed,hw]
  intro r hr'
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr'
  have hq : (v.drop (w.length/2) ++ v.take (w.length/2)).Perm w :=
    (List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop _ v))).trans
      (List.mem_permutations.mp hv)
  have hk := (List.mem_permutations.mp hv).length_eq
  obtain ⟨k,hk'⟩ := ho
  refine h.sep l hl hr _ _ ?_ ?_ (fun z hz => hS z (hq.mem_iff.mp hz)) ?_
  · rw [List.length_drop,List.length_take]; omega
  · rw [List.length_drop,List.length_take]; omega
  · exact (hq.pairwise_iff fun {x y} hxy => by rwa [dist_comm]).mpr hp

/-- On all large tori the same bounds hold with one unit to spare. -/
theorem Separated.eventually (h : Separated i j ν m ρ S R D c U Z) (ho : Odd m)
    (hν : BoundaryState β ν) :
    ∀ᶠ k in atTop, (∑ p ∈ D, c p * table i j (torusState N β (dyadicProjection k)) {p.1} {p.2} ≤ 2) ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ R → ∀ w : List Site, w.length = m → (∀ z ∈ w, z ∈ S) →
        w.Pairwise (fun x y => (l:ℝ) ≤ dist x y) →
        signed i j (torusState N β (dyadicProjection k)) D c w ≤
          (m.factorial + 1) * (Z * ((R:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m) := by
  have hm := (tendsto_finsetSum D fun p _ =>
    (table_limit hν i j {p.1} {p.2}).const_mul (c p)).eventually_le_const
      (h.mass.trans_lt one_lt_two)
  have hs : ∀ᶠ k in atTop, ∀ l ∈ Finset.Icc 1 R, ∀ t : Fin m → S,
      (List.ofFn fun a => (t a).val).Pairwise (fun x y => (l:ℝ) ≤ dist x y) →
      signed i j (torusState N β (dyadicProjection k)) D c (List.ofFn fun a => (t a).val) ≤
        (m.factorial + 1) * (Z * ((R:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m) := by
    refine (eventually_all_finset _).mpr fun l hl => eventually_all.mpr fun t => ?_
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hl
    by_cases hp : (List.ofFn fun a => (t a).val).Pairwise (fun x y => (l:ℝ) ≤ dist x y)
    · have hb : 0 < Z * ((R:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m := by
        have := h.factor
        have := h.scale
        have : (0:ℝ) < R := Nat.cast_pos.mpr h.radius
        have : (0:ℝ) < l := Nat.cast_pos.mpr hl
        positivity
      have he := h.signed_le ho hl hr (List.length_ofFn) (fun z hz => by
        obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hz
        exact (t a).2) hp
      refine ((signed_limit hν D c i j _).eventually_le_const (he.trans_lt ?_)).mono fun _ hk _ => hk
      linarith
    · exact Eventually.of_forall fun _ hq => (hp hq).elim
  filter_upwards [hm,hs] with k h₁ h₂
  refine ⟨h₁,fun l hl hr w hw hS hp => ?_⟩
  obtain ⟨t,rfl⟩ : ∃ t : Fin m → S, w = List.ofFn fun a => (t a).val := by
    subst hw
    exact ⟨fun a => ⟨w.get a,hS _ (List.get_mem _ _)⟩,(List.ofFn_get w).symm⟩
  exact h₂ l (Finset.mem_Icc.mpr ⟨hl,hr⟩) t hp

/-- The constant depends on the order `m` and the exponent `ρ` only. -/
theorem chain_moment (ho : Odd m) (hm : 3 ≤ m) (hg : 3 < (3-ρ) * (m:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)},
      i ≠ j → BoundaryState β ν →
      ∀ {S : Finset Site} {R : ℕ} {D : Finset (Site × Site)} {c : Site × Site → ℝ} {U Z : ℝ},
      Separated i j ν m ρ S R D c U Z →
      visits i j ν S D c ≤ K * (Z^(1/(m:ℝ)) * ((R:ℝ)^3 * U)) ∧
      reversal i j ν S D c ≤ K * visits i j ν S D c ^ (((m:ℝ)-2)/((m:ℝ)-1)) *
        (Z^(1/(m:ℝ)) * ((R:ℝ)^3 * U)) ^ ((m:ℝ)/((m:ℝ)-1)) := by
  have hf : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  obtain ⟨K,hK,hb⟩ := exists_moment hm hg (a := m.factorial + 1) (by linarith)
  refine ⟨4*K,by positivity,?_⟩
  intro N i j β ν hij hν S R D c U Z h
  have h₃ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hα : 0 ≤ ((m:ℝ)-2)/((m:ℝ)-1) := div_nonneg (by linarith) (by linarith)
  have hU := h.scale
  have hZ := h.factor
  let V := Z^(1/(m:ℝ)) * ((R:ℝ)^3 * U)
  have hV : 0 ≤ V := by positivity
  let v (k : ℕ) := visits i j (torusState N β (dyadicProjection k)) S D c
  have hv (k : ℕ) : 0 ≤ v k := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p _ =>
    mul_nonneg (h.nonneg p) (torus_nonneg hij hν.pos.le _ _ _)
  have he : ∀ᶠ k in atTop, v k ≤ 4*K*V ∧ reversal i j (torusState N β (dyadicProjection k)) S D c ≤
      4*K * v k ^ (((m:ℝ)-2)/((m:ℝ)-1)) * V ^ ((m:ℝ)/((m:ℝ)-1)) := by
    filter_upwards [h.eventually ho hν] with k hk
    let μ := mixture hν.pos.le i j (dyadicProjection k) D c
    obtain ⟨h₁,h₂⟩ := hb μ S R U Z h.radius h.subset hU hZ
      ((mixture_mass _ _ D hij h.nonneg).trans_le hk.1) h.base (fun l hl hr w hw hS hp =>
        (mixture_odd _ _ D hij h.nonneg w (hw ▸ ho)).trans (hk.2 l hl hr w hw hS hp))
    rw [integral_total _ _ S D hij h.nonneg] at h₁ h₂
    change v k / 2 ≤ K * V at h₁
    have hp := Real.rpow_le_rpow (div_nonneg (hv k) zero_le_two) (half_le_self (hv k)) hα
    have hw : 0 ≤ V ^ ((m:ℝ)/((m:ℝ)-1)) := Real.rpow_nonneg hV _
    constructor
    · nlinarith only [h₁,mul_nonneg hK.le hV]
    · refine (reversal_le hν.pos.le _ S D hij h.nonneg).trans ((mul_le_mul_of_nonneg_left h₂
        zero_le_four).trans ?_)
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hw
  have hl := visits_limit hν S D c i j
  exact ⟨le_of_tendsto hl (he.mono fun _ hk => hk.1),
    le_of_tendsto_of_tendsto (reversal_limit hν S D c i j)
      (((hl.rpow_const (Or.inr hα)).const_mul (4*K)).mul_const _) (he.mono fun _ hk => hk.2)⟩

theorem chain_first (ho : Odd m) (hm : 3 ≤ m) (hg : 3 < (3-ρ) * (m:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)},
      i ≠ j → BoundaryState β ν →
      ∀ {S : Finset Site} {R : ℕ} {D : Finset (Site × Site)} {c : Site × Site → ℝ} {U Z : ℝ},
      Separated i j ν m ρ S R D c U Z →
      ∑ x ∈ S, ∑ p ∈ D, c p * triple i j ν x p.1 p.2 ≤ K * (Z^(1/(m:ℝ)) * ((R:ℝ)^3 * U)) := by
  obtain ⟨K,hK,h⟩ := chain_moment ho hm hg
  exact ⟨K,hK,fun hij hν _ _ _ _ _ _ hs => (h hij hν hs).1⟩

theorem chain_second (ho : Odd m) (hm : 3 ≤ m) (hg : 3 < (3-ρ) * (m:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)},
      i ≠ j → BoundaryState β ν →
      ∀ {S : Finset Site} {R : ℕ} {D : Finset (Site × Site)} {c : Site × Site → ℝ} {U Z : ℝ},
      Separated i j ν m ρ S R D c U Z →
      ∑ x ∈ S, ∑ y ∈ S, |∑ p ∈ D, c p *
          (table i j ν {p.1,x,x} {p.2,y,y} - table i j ν {p.2,x,x} {p.1,y,y})| ≤
        K * (∑ x ∈ S, ∑ p ∈ D, c p * triple i j ν x p.1 p.2) ^ (((m:ℝ)-2)/((m:ℝ)-1)) *
          (Z^(1/(m:ℝ)) * ((R:ℝ)^3 * U)) ^ ((m:ℝ)/((m:ℝ)-1)) := by
  obtain ⟨K,hK,h⟩ := chain_moment ho hm hg
  exact ⟨K,hK,fun hij hν _ _ _ _ _ _ hs => (h hij hν hs).2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Chain
end
