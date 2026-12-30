module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Likelihood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Corner
import all ONModel3D.StatisticalMechanics.FiniteDLR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The combination of four partition functions which compares two
separated sets of a region is the logarithm of a ratio of conditional
densities. A separating set in between can be read piece by piece. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open Stress.Fixed.Construction.Displacement.Report.Layer
open Chain.Scale.Report.Gain.Carrier (logZ mixed)
open scoped InnerProductSpace
local notation "Ω" => SpinConfiguration 2

variable {A B C I O V : Finset Site} {σ : Ω}

/-- No bond has an end in both sets. -/
def Apart (A C : Finset Site) : Prop := Disjoint (incidentBonds A) (incidentBonds C)

private theorem field_left (h : Disjoint I O) (b : Site → SpinSpace 2) (ξ : Pattern 2 I)
    (η : Pattern 2 O) {x : Site} (hx : x ∉ O) :
    field (I ∪ O) b (joinPattern h ξ η) x = field I b ξ x := by
  by_cases hi : x ∈ I
  · have hu := Finset.mem_union_left O hi
    simp only [field,dite_eq_left hu,dite_eq_left hi,join_left h ξ η hi hu]
  · have hu : x ∉ I ∪ O := fun hh => (Finset.mem_union.mp hh).elim hi hx
    simp only [field,dite_eq_right hu,dite_eq_right hi]

private theorem field_right (h : Disjoint I O) (b : Site → SpinSpace 2) (ξ : Pattern 2 I)
    (η : Pattern 2 O) {x : Site} (hx : x ∉ I) :
    field (I ∪ O) b (joinPattern h ξ η) x = field O b η x := by
  by_cases hi : x ∈ O
  · have hu := Finset.mem_union_right I hi
    simp only [field,dite_eq_left hu,dite_eq_left hi,join_right h ξ η hi hu]
  · have hu : x ∉ I ∪ O := fun hh => (Finset.mem_union.mp hh).elim hx hi
    simp only [field,dite_eq_right hu,dite_eq_right hi]

theorem incident_union (I O : Finset Site) :
    incidentBonds (I ∪ O) = incidentBonds I ∪ incidentBonds O := by
  ext e
  simp only [Finset.mem_union,mem_incident]
  tauto

theorem Apart.ends (h : Apart I O) {e : Site × Fin 3} (he : e ∈ incidentBonds I) :
    e.1 ∉ O ∧ e.1 + Pi.single e.2 1 ∉ O := by
  have hn := Finset.disjoint_left.mp h he
  rw [mem_incident,not_or] at hn
  exact hn

theorem logZ_union (hd : Disjoint I O) (h : Apart I O) (σ : Ω) :
    logZ (I ∪ O) σ = logZ I σ + logZ O σ := by
  let b := fun x => (σ x).val
  have hw (ξ : Pattern 2 I) (η : Pattern 2 O) :
      weight betaChi (I ∪ O) b (joinPattern hd ξ η) = weight betaChi I b ξ * weight betaChi O b η := by
    change Real.exp (betaChi * ∑ e ∈ incidentBonds (I ∪ O), ⟪field (I ∪ O) b (joinPattern hd ξ η) e.1,
        field (I ∪ O) b (joinPattern hd ξ η) (e.1 + Pi.single e.2 1)⟫_ℝ) =
      Real.exp (betaChi * ∑ e ∈ incidentBonds I, ⟪field I b ξ e.1,field I b ξ (e.1 + Pi.single e.2 1)⟫_ℝ) *
      Real.exp (betaChi * ∑ e ∈ incidentBonds O, ⟪field O b η e.1,field O b η (e.1 + Pi.single e.2 1)⟫_ℝ)
    rw [← Real.exp_add,← mul_add,incident_union,Finset.sum_union h]
    refine congrArg (fun t => Real.exp (betaChi * t)) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun e he => ?_) (Finset.sum_congr rfl fun e he => ?_))
    · obtain ⟨h₁,h₂⟩ := h.ends he
      rw [field_left hd b ξ η h₁,field_left hd b ξ η h₂]
    · obtain ⟨h₁,h₂⟩ := Apart.ends (Disjoint.symm h) he
      rw [field_right hd b ξ η h₁,field_right hd b ξ η h₂]
  unfold logZ
  rw [split_integral hd (integrable_weight betaChi (I ∪ O) b)]
  simp only [hw,integral_const_mul,integral_mul_const]
  exact Real.log_mul (partition_pos betaChi I b).ne' (partition_pos betaChi O b).ne'

/-- Two sides of a region which are not joined by a bond do not interact. -/
theorem mixed_zero (hd : Disjoint I O) (h : Apart I O) (hA : A ⊆ I) (hC : C ⊆ O) (σ : Ω) :
    mixed (I ∪ O) A C σ = 0 := by
  have sub {J K : Finset Site} (hj : J ⊆ I) (hk : K ⊆ O) :
      logZ (J ∪ K) σ = logZ J σ + logZ K σ :=
    logZ_union (hd.mono hj hk) (h.mono (incident_mono hj) (incident_mono hk)) σ
  have hi : ∀ x ∈ I, x ∉ O := fun x hx => Finset.disjoint_left.mp hd hx
  have h₁ : (I ∪ O) \ A = (I \ A) ∪ O := by ext x; grind
  have h₂ : (I ∪ O) \ C = I ∪ (O \ C) := by ext x; grind
  have h₃ : (I ∪ O) \ (A ∪ C) = (I \ A) ∪ (O \ C) := by ext x; grind
  rw [mixed,h₁,h₂,h₃,sub (Finset.Subset.refl I) (Finset.Subset.refl O),
    sub Finset.sdiff_subset (Finset.Subset.refl O),sub (Finset.Subset.refl I) Finset.sdiff_subset,
    sub Finset.sdiff_subset Finset.sdiff_subset]
  ring

private def bond (σ : Ω) (e : Site × Fin 3) : ℝ := ⟪(σ e.1).val,(σ (e.1 + Pi.single e.2 1)).val⟫_ℝ

private theorem log_density (V : Finset Site) (σ : Ω) :
    Real.log (density V σ) = betaChi * (∑ e ∈ incidentBonds V, bond σ e) - logZ V σ := by
  have he (x : Site) : field V (fun x => (σ x).val) (read V σ) x = (σ x).val := by
    by_cases hx : x ∈ V
    · simp only [field,dite_eq_left hx]
      rfl
    · simp only [field,dite_eq_right hx]
  have hw : weight betaChi V (fun x => (σ x).val) (read V σ) =
      Real.exp (betaChi * ∑ e ∈ incidentBonds V, bond σ e) := by
    refine congrArg (fun t => Real.exp (betaChi * t)) (Finset.sum_congr rfl fun e _ => ?_)
    exact congrArg₂ (fun a b => ⟪a,b⟫_ℝ) (he e.1) (he _)
  rw [density,conditionalDensity,hw,Real.log_div (Real.exp_pos _).ne' (partition_pos _ _ _).ne',Real.log_exp]
  rfl

theorem log_cond (V U : Finset Site) (σ : Ω) :
    Real.log (cond V U σ) = Real.log (density V σ) - Real.log (density (V \ U) σ) :=
  Real.log_div (density_pos _ _).ne' (density_pos _ _).ne'

theorem mixed_eq (hA : A ⊆ B) (hC : C ⊆ B) (h : Apart A C) (σ : Ω) :
    mixed B A C σ = Real.log (cond (B \ C) A σ) - Real.log (cond B A σ) := by
  have hs (V : Finset Site) (hV : V ⊆ B) : (∑ e ∈ incidentBonds V, bond σ e) =
      ∑ e ∈ incidentBonds B, if e ∈ incidentBonds V then bond σ e else 0 := by
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr (incident_mono hV)]
  have hz : (∑ e ∈ incidentBonds B, bond σ e) - (∑ e ∈ incidentBonds (B \ A), bond σ e) -
      (∑ e ∈ incidentBonds (B \ C), bond σ e) + (∑ e ∈ incidentBonds (B \ (A ∪ C)), bond σ e) = 0 := by
    rw [hs B (Finset.Subset.refl B),hs _ Finset.sdiff_subset,hs _ Finset.sdiff_subset,
      hs _ Finset.sdiff_subset,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e he => ?_
    have hn : ¬ ((e.1 ∈ A ∨ target e ∈ A) ∧ (e.1 ∈ C ∨ target e ∈ C)) := fun hh =>
      Finset.disjoint_left.mp h (mem_incident.mpr hh.1) (mem_incident.mpr hh.2)
    have hb := mem_incident.mp he
    have a₁ := @hA e.1
    have a₂ := @hA (target e)
    have c₁ := @hC e.1
    have c₂ := @hC (target e)
    by_cases p₁ : e.1 ∈ A <;> by_cases p₂ : target e ∈ A <;> by_cases p₃ : e.1 ∈ C <;>
      by_cases p₄ : target e ∈ C <;> by_cases p₅ : e.1 ∈ B <;> by_cases p₆ : target e ∈ B <;>
      simp_all [mem_incident]
  have hu : (B \ C) \ A = B \ (A ∪ C) := by ext x; grind
  rw [log_cond,log_cond,hu,log_density,log_density,log_density,log_density,mixed]
  linear_combination betaChi * hz

/-- The part of B left when the first j pieces have been read. -/
def rest (B : Finset Site) (U : ℕ → Finset Site) (j : ℕ) : Finset Site := B \ (Finset.range j).biUnion U

theorem rest_zero (B : Finset Site) (U : ℕ → Finset Site) : rest B U 0 = B := by simp [rest]

theorem rest_succ (B : Finset Site) (U : ℕ → Finset Site) (j : ℕ) :
    rest B U (j+1) = rest B U j \ U j := by
  ext x
  simp only [rest,Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_range,Nat.lt_succ_iff_lt_or_eq]
  grind

/-- Exact expansion along the pieces U of a separating set. The first sum
is the information of each piece about its surroundings. All other
logarithms are likelihood ratios. -/
theorem expand (hA : A ⊆ B) (hC : C ⊆ B) (h : Apart A C) (U : ℕ → Finset Site) (M : ℕ)
    (hA' : A ⊆ rest B U M) (hC' : C ⊆ rest B U M) (hs : mixed (rest B U M) A C σ = 0)
    (N : ℕ → Finset Site) (q : ℕ → Ω → ℝ) (hq : ∀ j, 0 < q j σ) :
    mixed B A C σ = (∑ j ∈ Finset.range M, Real.log (cond (N j) (U j) σ / q j σ)) +
      (∑ j ∈ Finset.range M, Real.log (cond (rest B U j \ A) (U j) σ / cond (N j) (U j) σ)) +
      (∑ j ∈ Finset.range M, Real.log (q j σ / cond (rest B U j) (U j) σ)) +
        Real.log (cond (B \ C) A σ / cond (rest B U M \ C) A σ) := by
  let L (V : Finset Site) := Real.log (density V σ)
  let G (j : ℕ) := L (rest B U j \ A) - L (rest B U j)
  have ht (j : ℕ) : Real.log (cond (N j) (U j) σ / q j σ) +
      Real.log (cond (rest B U j \ A) (U j) σ / cond (N j) (U j) σ) +
      Real.log (q j σ / cond (rest B U j) (U j) σ) = G j - G (j+1) := by
    have hu : (rest B U j \ A) \ U j = rest B U (j+1) \ A := by
      rw [rest_succ]
      ext x
      grind
    rw [Real.log_div (cond_pos _ _ _).ne' (hq j).ne',Real.log_div (cond_pos _ _ _).ne' (cond_pos _ _ _).ne',
      Real.log_div (hq j).ne' (cond_pos _ _ _).ne',log_cond (rest B U j \ A),log_cond (rest B U j),hu,
      ← rest_succ]
    change _ = (L _ - L _) - (L _ - L _)
    ring
  have hsum : (∑ j ∈ Finset.range M, (Real.log (cond (N j) (U j) σ / q j σ) +
      Real.log (cond (rest B U j \ A) (U j) σ / cond (N j) (U j) σ) +
      Real.log (q j σ / cond (rest B U j) (U j) σ))) = G 0 - G M := by
    rw [Finset.sum_congr rfl fun j _ => ht j]
    exact Finset.sum_range_sub' G M
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  rw [mixed_eq hA' hC' h] at hs
  rw [mixed_eq hA hC h,Real.log_div (cond_pos _ _ _).ne' (cond_pos _ _ _).ne']
  have h₀ : G 0 = - Real.log (cond B A σ) := by
    simp only [G,rest_zero]
    rw [log_cond]
    ring
  have h₁ : G M = - Real.log (cond (rest B U M) A σ) := by
    rw [log_cond]
    ring
  linarith only [hsum,hs,h₀,h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
