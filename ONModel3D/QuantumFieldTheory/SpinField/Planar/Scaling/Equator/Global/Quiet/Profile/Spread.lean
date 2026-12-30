module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import Mathlib.Tactic.Linarith

/-! From realizing sequences to a neighbourhood. A property of lattice
widths with an increasing parameter that holds eventually on every
sequence realizing a law of a compact set holds, with one parameter, at
all large widths whose rescaled law is close to that set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set
open Stress.Fixed.Construction.Response (mesh mesh_vanishing)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {F : Set (FieldLaw 2)} {G : ℝ → ℕ → Prop}

/-- Integer widths whose rescaled law tends to a fixed law. -/
@[expose] noncomputable def near (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (P : FieldLaw 2) : Filter ℕ :=
  atTop ⊓ comap mesh (atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 P))

theorem near_ge (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (P : FieldLaw 2) :
    atTop ⊓ comap (fun R : ℕ => law ν S (probeUnit ν S p) (mesh R)) (𝓝 P) ≤ near ν S p P := by
  refine le_inf inf_le_left ?_
  rw [comap_inf,comap_comap]
  exact le_inf (inf_le_left.trans
    (Ratio.tendsto_atBot_of_vanishing mesh_vanishing).le_comap) inf_le_right

/-- Weak convergence along integer widths is a realization after a subsequence. -/
theorem realize (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    {u : ℕ → ℕ} (hg : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (u i))) atTop (𝓝 P)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Realizes ν S p (u ∘ k) P := by
  obtain ⟨k,hk,hm⟩ := strictMono_subseq_of_tendsto_atTop hg
  have hj : StrictMono fun i => k (i+1) := fun i j hij => hk (Nat.succ_lt_succ hij)
  have hv : StrictMono fun i => u (k (i+1)) := fun i j hij => hm (Nat.succ_lt_succ hij)
  have hpos (i : ℕ) : 0 < u (k (i+1)) := (Nat.zero_le _).trans_lt (hm (Nat.succ_pos i))
  refine ⟨_,hj,hv,hpos,Selection.probe_limit_of_tendsto hν hS hp (vanishing_reciprocal hv hpos) ?_⟩
  exact (hl.comp hj.tendsto_atTop).congr fun i => by
    simp only [Function.comp_apply]
    rw [Sphere.Barrier.integer_eq (hpos i)]

theorem near_eventually (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hG : ∀ {K L : ℝ} {n : ℕ}, K ≤ L → G K n → G L n)
    (h : ∀ u : ℕ → ℕ, Realizes ν S p u P → ∃ K : ℝ, ∀ᶠ i in atTop, G K (u i)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R in near ν S p P, G K R := by
  have : (atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 P)).IsCountablyGenerated :=
    Orbit.visit_countablyGenerated hν hS hp P
  have : (near ν S p P).IsCountablyGenerated := by unfold near; infer_instance
  by_contra hc
  push Not at hc
  obtain ⟨V,hV⟩ := (near ν S p P).exists_antitone_basis
  have hx (n : ℕ) : ∃ R ∈ V n, ¬ G (n+1) R := by
    obtain ⟨R,hR,hr⟩ := ((hc (n+1) (by positivity)).and_eventually (hV.mem n)).exists
    exact ⟨R,hr,hR⟩
  choose u hu hn using hx
  have ht : Tendsto u atTop (near ν S p P) := hV.tendsto hu
  have h₁ := (tendsto_comap_iff.mp (ht.mono_right inf_le_right)).mono_right inf_le_right
  have h₂ := tendsto_comap_iff.mp h₁
  obtain ⟨k,hk,hr⟩ := realize hν hS hp (ht.mono_right inf_le_left) h₂
  obtain ⟨K,he⟩ := h _ hr
  obtain ⟨i,hi,hK⟩ := (he.and ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk.tendsto_atTop
    |>.eventually_ge_atTop K)).exists
  exact hn _ (hG (hK.trans (le_add_of_nonneg_right zero_le_one)) hi)

/-- A common parameter, a common neighbourhood and a common first width. -/
theorem spread (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hG : ∀ {K L : ℝ} {n : ℕ}, K ≤ L → G K n → G L n) (hc : IsCompact F)
    (h : ∀ P ∈ F, ∀ u : ℕ → ℕ, Realizes ν S p u P → ∃ K : ℝ, ∀ᶠ i in atTop, G K (u i)) :
    ∃ K : ℝ, 0 < K ∧ ∃ O : Set (FieldLaw 2), IsOpen O ∧ F ⊆ O ∧ ∃ R₀ : ℕ, ∀ R ≥ R₀,
      law ν S (probeUnit ν S p) (mesh R) ∈ O → G K R := by
  let Q (s : Set (FieldLaw 2)) := ∃ K : ℝ, 0 < K ∧ ∃ O : Set (FieldLaw 2), IsOpen O ∧ s ⊆ O ∧
    ∃ R₀ : ℕ, ∀ R ≥ R₀, law ν S (probeUnit ν S p) (mesh R) ∈ O → G K R
  refine hc.induction_on (p := Q) ⟨1,one_pos,∅,isOpen_empty,Subset.rfl,0,fun _ _ h => h.elim⟩
    (fun _ _ hs ⟨K,hK,O,ho,hO,h⟩ => ⟨K,hK,O,ho,hs.trans hO,h⟩) ?_ ?_
  · rintro s t ⟨K,hK,O,ho,hs,R,hR⟩ ⟨L,_,U,hu,ht,N,hN⟩
    refine ⟨max K L,hK.trans_le (le_max_left ..),O ∪ U,ho.union hu,union_subset_union hs ht,
      max R N,fun r hr hm => ?_⟩
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hr
    exact hm.elim (fun h => hG (le_max_left ..) (hR r h₁ h))
      (fun h => hG (le_max_right ..) (hN r h₂ h))
  · intro P hP
    obtain ⟨K,hK,he⟩ := near_eventually (G := G) (P := P) hν hS hp hG (h P hP)
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_inf_iff_superset.mp (near_ge ν S p P he)
    obtain ⟨U,hU,hUB⟩ := mem_comap.mp hB
    obtain ⟨R,hR⟩ := mem_atTop_sets.mp hA
    obtain ⟨O,hO,ho,hPO⟩ := mem_nhds_iff.mp hU
    exact ⟨O,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hPO),K,hK,O,ho,Subset.rfl,R,
      fun r hr hm => hAB ⟨hR r hr,hUB (hO hm)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
