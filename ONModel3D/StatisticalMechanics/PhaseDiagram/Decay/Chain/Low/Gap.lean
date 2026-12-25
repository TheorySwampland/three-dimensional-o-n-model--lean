module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Floor

/-! Removing a repeated coordinate projection by a small translation of an entire side
along a face diagonal, ward/flux/chart.md, 消除所有退化投影. We need the Lipschitz bound
`word_slide` only, so we break one tie at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {p : Fin n → Space} {b : Fin 3} {z L : ℝ}

open QFTInfra.LatticeMaximalCorrelation (Normal)

/-- Pairs still having the same first coordinate. -/
def ties (p : Fin n → Space) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun k => k.1 ≠ k.2 ∧ p k.1 0 = p k.2 0

theorem mem_ties (p : Fin n → Space) (k l : Fin n) :
    (k,l) ∈ ties p ↔ k ≠ l ∧ p k 0 = p l 0 := by simp [ties]

/-- Projection on a face diagonal. -/
def beam (b : Fin 3) (p : Space) := p 0 + p b

/-- The face diagonal separates two points with identical first coordinates. -/
theorem cut_tie (hp : Function.Injective p) (ht : (ties p).Nonempty) :
    ∃ (b : Fin 3) (z : ℝ), 0 ≠ b ∧ (∀ k, beam b (p k) ≠ z) ∧
      ∃ k l, (k,l) ∈ ties p ∧ beam b (p k) < z ∧ z < beam b (p l) := by
  obtain ⟨⟨k,l⟩,hkl⟩ := ht
  obtain ⟨hne,he⟩ := (mem_ties p k l).mp hkl
  obtain ⟨b,hb⟩ : ∃ b, p k b ≠ p l b := by
    by_contra! h
    exact hne (hp (PiLp.ext h))
  have hb0 : 0 ≠ b := fun h => hb (h ▸ he)
  have h1 : beam b (p k) ≠ beam b (p l) := by simp [beam,he,hb]
  let T := Set.range fun r => beam b (p r)
  rcases lt_or_gt_of_ne h1 with h | h
  · obtain ⟨z,hz,hn⟩ := (Set.Ioo_infinite h).exists_notMem_finite (show T.Finite from Set.finite_range _)
    exact ⟨b,z,hb0,fun r he => hn ⟨r,he⟩,k,l,hkl,hz⟩
  · obtain ⟨z,hz,hn⟩ := (Set.Ioo_infinite h).exists_notMem_finite (show T.Finite from Set.finite_range _)
    exact ⟨b,z,hb0,fun r he => hn ⟨r,he⟩,l,k,(mem_ties _ _ _).mpr ⟨hne.symm,he.symm⟩,hz⟩

/-- Translate the upper part of a table by an integer number of lattice steps. -/
def upperStep (m : Normal) (z : ℝ) (b : Fin 3) (p : Fin n → Space) (x : Fin n → Site)
    (s : ℕ) (k : Fin n) : Site :=
  if beam b (p k) < z then x k else (s : ℤ) • m.v + x k

/-- The corresponding translation in continuum units. -/
def upperPoint (m : Normal) (z : ℝ) (b : Fin 3) (p : Fin n → Space) (δ : ℝ) (k : Fin n) : Space :=
  if beam b (p k) < z then p k else δ • point 1 m.v + p k

theorem upper_ties (hp : Function.Injective p) (hL : ∀ k, ‖p k‖ < L)
    (ht : ∃ k l, (k,l) ∈ ties p ∧ beam b (p k) < z ∧ z < beam b (p l))
    (m : Normal) (hm : m.v 0 = 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, let q := upperPoint m z b p δ
      Function.Injective q ∧ (∀ k, ‖q k‖ < L) ∧ (ties q).card < (ties p).card := by
  let q := upperPoint m z b p
  have hq (k) : Tendsto (fun δ => q δ k) (𝓝[>] 0) (𝓝 (p k)) := by
    simp only [q,upperPoint]
    split_ifs
    · exact tendsto_const_nhds
    · have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (h.smul_const (point 1 m.v)).add_const (p k)
  have h1 : ∀ᶠ δ in 𝓝[>] 0, ∀ k l, k ≠ l → q δ k ≠ q δ l := eventually_all.mpr fun k =>
    eventually_all.mpr fun l => eventually_all.mpr fun hkl =>
      (((hq k).sub (hq l)).eventually_ne (sub_ne_zero.mpr (hp.ne hkl))).mono fun _ h => sub_ne_zero.mp h
  have h2 : ∀ᶠ δ in 𝓝[>] 0, ∀ k l, p k 0 ≠ p l 0 → q δ k 0 ≠ q δ l 0 := by
    have h3 (k) : Tendsto (fun δ => q δ k 0) (𝓝[>] 0) (𝓝 (p k 0)) :=
      ((EuclideanSpace.proj 0).continuous.tendsto _).comp (hq k)
    exact eventually_all.mpr fun k => eventually_all.mpr fun l => eventually_all.mpr fun hkl =>
      (((h3 k).sub (h3 l)).eventually_ne (sub_ne_zero.mpr hkl)).mono fun _ h => sub_ne_zero.mp h
  filter_upwards [h1,h2,eventually_all.mpr fun k => (hq k).norm.eventually_lt_const (hL k),
    self_mem_nhdsWithin] with δ ha hb hc hd
  have hδ : 0 < δ := hd
  have hsub : ties (q δ) ⊆ ties p := by
    rintro ⟨k,l⟩ hk
    obtain ⟨hkl,he⟩ := (mem_ties _ _ _).mp hk
    exact (mem_ties _ _ _).mpr ⟨hkl,by_contra fun hn => hb k l hn he⟩
  refine ⟨fun {k l} h => by_contra fun h' => ha _ _ h' h,hc,Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset hsub).mpr ?_)⟩
  obtain ⟨k,l,hkl,hk,hl⟩ := ht
  refine ⟨(k,l),hkl,fun h => ?_⟩
  have he := ((mem_ties _ _ _).mp h).2
  simp only [q,upperPoint,hk,ite_true,not_lt.mpr hl.le,ite_false,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,Tensor.point_apply,hm,Int.cast_one,Nat.cast_one,div_one,mul_one] at he
  linarith [((mem_ties _ _ _).mp hkl).2]

theorem upper_limit {ι : Type} {l : Filter ι} {R : ι → ℕ} {x : ι → Fin n → Site}
    (hR : Tendsto R l atTop) (hx : ∀ k, Tendsto (fun t => point (R t) (x t k)) l (𝓝 (p k)))
    (m : Normal) (z : ℝ) (b : Fin 3) {δ : ℝ} (hδ : 0 < δ) (k : Fin n) :
    Tendsto (fun t => point (R t) (upperStep m z b p (x t) ⌊δ * R t⌋₊ k)) l
      (𝓝 (upperPoint m z b p δ k)) := by
  simp only [upperStep,upperPoint]
  split_ifs
  · exact hx k
  have h1 : Tendsto (fun t => (1:ℝ) / R t) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hR)
  have h2 : Tendsto (fun t => (⌊δ * R t⌋₊ : ℝ) / R t) l (𝓝 δ) := by
    have h3 := tendsto_const_nhds (x := δ) (f := l)
    have h4 := h3.sub h1
    rw [sub_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h3 ?_ ?_
    · filter_upwards [hR.eventually (eventually_ge_atTop 1)] with t ht
      have ht' : (0:ℝ) < R t := by exact_mod_cast ht
      rw [sub_le_iff_le_add,← add_div,le_div_iff₀ ht']
      exact (Nat.lt_floor_add_one _).le
    · filter_upwards [hR.eventually (eventually_ge_atTop 1)] with t ht
      have ht' : (0:ℝ) < R t := by exact_mod_cast ht
      rw [div_le_iff₀ ht']
      exact Nat.floor_le (by positivity)
  refine ((h2.smul_const (point 1 m.v)).add (hx k)).congr fun t => ?_
  ext w
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Tensor.point_apply,Pi.add_apply,
    Pi.smul_apply]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
