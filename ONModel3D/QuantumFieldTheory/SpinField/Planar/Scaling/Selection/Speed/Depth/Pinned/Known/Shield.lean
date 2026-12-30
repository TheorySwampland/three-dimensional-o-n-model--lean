module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Known.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Information between two finite sets of spins when a third finite set
is known. A shield of pieces between the two sets bounds it by the
surprises of the pieces, up to logarithms of likelihood ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open LayerBridge.Surface (InRegion inRegion_of_gibbs)
open Scaling.Equator.Window.Ramp.Budget (actual positive)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {J A C : Finset Site} {U : ℕ → Finset Site} {L M : ℕ} {o : ℕ → Site} {σ : Ω}

/-- Pointwise information of A about C when J is known. -/
def info (ν : ProbabilityMeasure Ω) (J C A : Finset Site) (σ : Ω) : ℝ :=
  Real.log (known ν (J ∪ C) A σ / known ν J A σ)

/-- The spins known after j pieces. -/
def past (J : Finset Site) (U : ℕ → Finset Site) (j : ℕ) : Finset Site := J ∪ (range j).biUnion U

theorem past_zero (J : Finset Site) (U : ℕ → Finset Site) : past J U 0 = J := by simp [past]

theorem past_succ (J : Finset Site) (U : ℕ → Finset Site) (j : ℕ) : past J U (j+1) = past J U j ∪ U j := by
  ext x
  simp only [past,mem_union,mem_biUnion,mem_range,Nat.lt_succ_iff_lt_or_eq]
  grind

theorem past_mono (J : Finset Site) (U : ℕ → Finset Site) {i j : ℕ} (h : i ≤ j) : past J U i ⊆ past J U j :=
  union_subset_union (Subset.refl J) (biUnion_subset_biUnion_of_subset_left U (range_mono h))

theorem log_known (ν : ProbabilityMeasure Ω) (J U : Finset Site) (σ : Ω) :
    Real.log (known ν J U σ) = Real.log (actual ν (J ∪ U) σ) - Real.log (actual ν J σ) :=
  Real.log_div (positive ..).ne' (positive ..).ne'

/-- Spins which are still free near a piece. -/
def free (o : Site) (L : ℕ) (J : Finset Site) : Finset Site := scope o L \ J

structure Shield (ν : ProbabilityMeasure Ω) (J A C : Finset Site) (L M : ℕ) (o : ℕ → Site)
    (U : ℕ → Finset Site) : Prop where
  zero : ∀ σ, known ν (past J U M ∪ C) A σ = known ν (past J U M) A σ
  apart : Disjoint (past J U M ∪ C) A
  fresh : ∀ j < M, Disjoint (past J U j) (U j)
  small : ∀ j < M, U j ⊆ move (o j) (box (3*L+1))
  rect : ∀ j < M, ∃ K : Finset (Site × Site), K.card ≤ 343 ∧
    pins (o j) L (free (o j) L (past J U j)) = K.biUnion Layer.rect
  away : ∀ j < M, Disjoint A (move (o j) (box (4 * width L)))

/-- The likelihood ratios of a shield. -/
def slip (ν : ProbabilityMeasure Ω) (J A C : Finset Site) (L M : ℕ) (o : ℕ → Site) (U : ℕ → Finset Site) :
    Option (ℕ × Bool) → Ω → ℝ
  | none => fun σ => known ν (J ∪ C) A σ / known ν (past J U M ∪ C) A σ
  | some (j,true) => if j < M then
      fun σ => known ν (past J U j ∪ A) (U j) σ / cond (core (o j) L (free (o j) L (past J U j))) (U j) σ else fun _ => 1
  | some (j,false) => if j < M then
      fun σ => known (Block.law (o j) (5 * width L)) (pins (o j) L (free (o j) L (past J U j))) (U j) σ /
        known ν (past J U j) (U j) σ else fun _ => 1

theorem slip_pos (i : Option (ℕ × Bool)) (σ : Ω) : 0 < slip ν J A C L M o U i σ := by
  rcases i with _ | ⟨j,_ | _⟩
  · exact div_pos (known_pos ..) (known_pos ..)
  · by_cases hj : j < M
    · simp only [slip,ite_eq_left hj]
      exact div_pos (known_pos ..) (known_pos ..)
    · simp only [slip,ite_eq_right hj,zero_lt_one]
  · by_cases hj : j < M
    · simp only [slip,ite_eq_left hj]
      exact div_pos (known_pos ..) (cond_pos ..)
    · simp only [slip,ite_eq_right hj,zero_lt_one]

theorem pins_free (o : Site) (L : ℕ) (J : Finset Site) : pins o L (free o L J) = scope o L ∩ J := by
  unfold pins free
  ext x
  grind

theorem Shield.piece (w : Shield ν J A C L M o U) {j : ℕ} (hj : j < M) :
    U j ⊆ core (o j) L (free (o j) L (past J U j)) := by
  have h : U j ⊆ scope (o j) L := (w.small j hj).trans
    (map_subset_map.mpr (Critical.Cut.box_subset (by unfold width; omega)))
  refine subset_inter (subset_sdiff.mpr ⟨h,(w.fresh j hj).symm⟩) ((w.small j hj).trans
    (map_subset_map.mpr (Critical.Cut.box_subset (by unfold width; omega))))

theorem dependsOn_known {S : Finset Site} (π : ProbabilityMeasure Ω) (hJ : J ⊆ S) (hA : A ⊆ S) :
    DependsOn (known π J A) (S : Set Site) := fun _ _ h => congrArg₂ (· / ·)
  (actual_known π (J ∪ A) fun x hx => h x (union_subset hJ hA hx)) (actual_known π J fun x hx => h x (hJ hx))

private theorem compact_integrable {f : Ω → ℝ} (hf : Continuous f) (ν : ProbabilityMeasure Ω) :
    Integrable f ν.toMeasure := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem Shield.slip_mean (w : Shield ν J A C L M o U) (hν : IsFreeBoundaryState betaChi ν) (i : Option (ℕ × Bool)) :
    Integrable (slip ν J A C L M o U i) ν.toMeasure ∧ (∫ σ, slip ν J A C L M o U i σ ∂ν.toMeasure) ≤ 1 := by
  have hr (N : Finset Site) : InRegion betaChi N ν := inRegion_of_gibbs (free_isGibbs hν) N
  have one : Integrable (fun _ : Ω => (1:ℝ)) ν.toMeasure ∧ (∫ _ : Ω, (1:ℝ) ∂ν.toMeasure) ≤ 1 :=
    ⟨integrable_const _,by simp⟩
  rcases i with _ | ⟨j,_ | _⟩
  · have hs : J ∪ C ⊆ past J U M ∪ C := union_subset_union subset_union_left (Subset.refl C)
    exact ⟨compact_integrable ((continuous_known ..).div (continuous_known ..) fun σ => (known_pos ..).ne') ν,
      known_ratio (hr _) w.apart (continuous_known ..)
        (dependsOn_known ν (hs.trans subset_union_left) subset_union_right)
        fun σ => (known_mass (hr _) (w.apart.mono_left hs) σ).le⟩
  · by_cases hj : j < M
    · simp only [slip,ite_eq_left hj]
      have hp : pins (o j) L (free (o j) L (past J U j)) ⊆ past J U j := by
        rw [pins_free]
        exact inter_subset_right
      have hd := (w.fresh j hj).mono_left hp
      have hi : pins (o j) L (free (o j) L (past J U j)) ∪ U j ⊆ scope (o j) L := union_subset sdiff_subset
        ((w.piece hj).trans ((subset_neighborhood _).trans (core_inside _ _ _)))
      exact ⟨compact_integrable ((continuous_known ..).div (continuous_known ..) fun σ => (known_pos ..).ne') ν,
        known_ratio (hr _) (w.fresh j hj) (continuous_known ..)
          (dependsOn_known _ (hp.trans subset_union_left) subset_union_right)
          fun σ => (known_mass ((law_region (o j) L).mono hi) hd σ).le⟩
    · simpa only [slip,ite_eq_right hj] using one
  · by_cases hj : j < M
    · simp only [slip,ite_eq_left hj]
      have hd : Disjoint (past J U j ∪ A) (core (o j) L (free (o j) L (past J U j))) := by
        refine disjoint_left.mpr fun x hx hy => ?_
        obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
        rcases mem_union.mp hx with h | h
        · exact (mem_sdiff.mp h₁).2 h
        · exact disjoint_left.mp (w.away j hj) h h₂
      exact ⟨compact_integrable ((continuous_known ..).div (continuous_cond _ _) fun σ => (cond_pos ..).ne') ν,
        (normal_known (hr _) (w.piece hj) hd).mean (w.piece hj) (hr _)⟩
    · simpa only [slip,ite_eq_right hj] using one

theorem info_negative (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint (J ∪ C) A) :
    Integrable (fun σ => Real.exp (-info ν J C A σ)) ν.toMeasure ∧ (∫ σ, Real.exp (-info ν J C A σ) ∂ν.toMeasure) ≤ 1 := by
  have hr (N : Finset Site) : InRegion betaChi N ν := inRegion_of_gibbs (free_isGibbs hν) N
  have he (σ : Ω) : Real.exp (-info ν J C A σ) = known ν J A σ / known ν (J ∪ C) A σ := by
    rw [info,← Real.log_inv,inv_div,Real.exp_log (div_pos (known_pos ..) (known_pos ..))]
  simp only [he]
  exact ⟨compact_integrable ((continuous_known ..).div (continuous_known ..) fun σ => (known_pos ..).ne') ν,
    known_ratio (hr _) hd (continuous_known ..)
      (dependsOn_known ν (subset_union_left.trans subset_union_left) subset_union_right)
      fun σ => (known_mass (hr _) (hd.mono_left subset_union_left) σ).le⟩

theorem Shield.upper (w : Shield ν J A C L M o U) {M' : ℕ} (hM : M ≤ M') (σ : Ω) :
    info ν J C A σ ≤ (∑ j ∈ range M, surprise (o j) L (free (o j) L (past J U j)) (U j) σ) +
      ∑ i : Option (Fin M' × Bool), max (Real.log (slip ν J A C L M o U (i.map fun p => (p.1.val,p.2)) σ)) 0 := by
  let Φ (S : Finset Site) := Real.log (actual ν S σ)
  let G (j : ℕ) := Φ (past J U j) - Φ (past J U j ∪ A)
  let r₁ (j : ℕ) := gain (Block.law (o j) (5 * width L)) (core (o j) L (free (o j) L (past J U j)))
    (pins (o j) L (free (o j) L (past J U j))) (U j) σ
  let r₂ (j : ℕ) := Real.log (known ν (past J U j ∪ A) (U j) σ / cond (core (o j) L (free (o j) L (past J U j))) (U j) σ)
  let r₃ (j : ℕ) := Real.log (known (Block.law (o j) (5 * width L)) (pins (o j) L (free (o j) L (past J U j))) (U j) σ /
    known ν (past J U j) (U j) σ)
  have ht (j : ℕ) : r₁ j + r₂ j + r₃ j = G j - G (j+1) := by
    have hu : past J U j ∪ A ∪ U j = past J U (j+1) ∪ A := by rw [past_succ,union_right_comm]
    simp only [r₁,r₂,r₃,gain]
    rw [Real.log_div (cond_pos ..).ne' (known_pos ..).ne',Real.log_div (known_pos ..).ne' (cond_pos ..).ne',
      Real.log_div (known_pos ..).ne' (known_pos ..).ne',log_known ν,log_known ν (past J U j),hu,← past_succ]
    ring
  have hsum : (∑ j ∈ range M, (r₁ j + r₂ j + r₃ j)) = G 0 - G M := by
    rw [sum_congr rfl fun j _ => ht j]
    exact sum_range_sub' G M
  rw [sum_add_distrib,sum_add_distrib] at hsum
  have hz := congrArg Real.log (w.zero σ)
  have he : info ν J C A σ = (∑ j ∈ range M, r₁ j) + (∑ j ∈ range M, r₂ j) + (∑ j ∈ range M, r₃ j) +
      Real.log (known ν (J ∪ C) A σ / known ν (past J U M ∪ C) A σ) := by
    rw [hsum,info,Real.log_div (known_pos ..).ne' (known_pos ..).ne',Real.log_div (known_pos ..).ne' (known_pos ..).ne',
      hz,log_known ν J,log_known ν (past J U M)]
    simp only [G,Φ,past_zero]
    ring
  have part (b : Bool) (f : ℕ → ℝ)
      (hf : ∀ j < M, f j ≤ max (Real.log (slip ν J A C L M o U (some (j,b)) σ)) 0) :
      (∑ j ∈ range M, f j) ≤ ∑ j : Fin M', max (Real.log (slip ν J A C L M o U (some (j.val,b)) σ)) 0 := by
    refine (sum_le_sum fun j hj => hf j (mem_range.mp hj)).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun j => max (Real.log (slip ν J A C L M o U (some (j,b)) σ)) 0) M']
    exact sum_le_sum_of_subset_of_nonneg (range_mono hM) fun _ _ _ => le_max_right _ _
  have h₁ := part true r₂ fun j hj => by
    simp only [slip,ite_eq_left hj]
    exact le_max_left _ _
  have h₂ := part false r₃ fun j hj => by
    simp only [slip,ite_eq_left hj]
    exact le_max_left _ _
  have h₃ : (∑ j ∈ range M, r₁ j) ≤ ∑ j ∈ range M, surprise (o j) L (free (o j) L (past J U j)) (U j) σ :=
    sum_le_sum fun _ _ => le_max_left _ _
  have h₄ : Real.log (known ν (J ∪ C) A σ / known ν (past J U M ∪ C) A σ) ≤
      max (Real.log (slip ν J A C L M o U none σ)) 0 := le_max_left _ _
  rw [he,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Option.map_none,Option.map_some,Fintype.sum_bool,sum_add_distrib]
  linarith only [h₁,h₂,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
