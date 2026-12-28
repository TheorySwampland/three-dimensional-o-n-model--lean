module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Local

/-!
# The boundary data of a pinned local kernel

After pinning part of the inner neighborhood the central tile still
belongs to the free coordinates. The only remaining boundary data are
the pinned spins and the fourth ring.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

def pinsets (v : Site) : Finset (Finset Site) :=
  ((move v (box 3)).erase v).powerset

def ring (c : Site) (L : ℕ) (v : Site) := ball c L v 4 \ ball c L v 3

variable {c v : Site} {L : ℕ} {J : Finset Site}

theorem mem_pinsets : J ∈ pinsets v ↔ J ⊆ move v (box 3) ∧ v ∉ J := by
  rw [pinsets,Finset.mem_powerset,Finset.subset_erase]

theorem tile_free (hj : J ∈ pinsets v) :
    tile c L v ⊆ ball c L v 3 \ region c L J := by
  intro x hx
  rw [Finset.mem_sdiff,mem_ball,mem_region,mem_tile.mp hx,mem_move_box]
  exact ⟨by simp, (mem_pinsets.mp hj).2⟩

theorem free_eq (c : Site) (L : ℕ) (v : Site) (J : Finset Site) :
    ball c L v 3 \ region c L J = region c L (move v (box 3) \ J) := by
  ext x
  rw [Finset.mem_sdiff,mem_ball,mem_region,mem_region,Finset.mem_sdiff]

theorem pin_collar (c : Site) (L : ℕ) (v : Site) (J : Finset Site) :
    region c L (collar (move v (box 3) \ J)) ⊆ region c L J ∪ ring c L v := by
  intro x hx
  obtain ⟨hn,i,hi,hd⟩ := mem_collar.mp (mem_region.mp hx)
  by_cases h : index c L x ∈ J
  · exact Finset.mem_union_left _ (mem_region.mpr h)
  refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_,?_⟩)
  · have hm := (mem_move_box ..).mp (Finset.mem_sdiff.mp hi).1
    rw [mem_ball,mem_move_box,Nat.cast_ofNat]
    rw [Nat.cast_ofNat] at hm
    exact (norm_sub_le_norm_sub_add_norm_sub _ i _).trans (by linarith)
  · exact fun he => hn (Finset.mem_sdiff.mpr ⟨mem_ball.mp he,h⟩)

private theorem read_eq {D : Finset Site} {p q : Grid.Law}
    (h : ∀ {f : Observable} {A : ℝ}, Test f A → DependsOn f (D : Set Site) →
      (∫ σ, f σ ∂p.toMeasure) = ∫ σ, f σ ∂q.toMeasure) :
    p.toMeasure.map (read D) = q.toMeasure.map (read D) := by
  apply Measure.ext
  intro s hs
  let g : Pattern 2 D → ℝ := s.indicator 1
  have hg : Measurable g := measurable_one.indicator hs
  have hb (x : Pattern 2 D) : |g x| ≤ 1 := by
    simp only [g,Set.indicator]
    split <;> simp
  have he (μ : Grid.Law) : μ.toMeasure.map (read D) s =
      ENNReal.ofReal (∫ σ, g (read D σ) ∂μ.toMeasure) := by
    rw [← ofReal_measureReal (measure_ne_top (μ.toMeasure.map (read D)) s),
      ← integral_indicator_one hs]
    exact congrArg ENNReal.ofReal
      (integral_map_of_stronglyMeasurable (continuous_read D).measurable hg.stronglyMeasurable)
  rw [he,he]
  apply congrArg ENNReal.ofReal
  exact h (A := 1) ⟨hg.comp (continuous_read D).measurable,fun _ => hb _⟩
    (fun σ τ hστ => congrArg g (funext fun x => hστ x x.property))

variable {I : Type} [Fintype I] (S : I × Fin 2 → Observable)
    (hS : ∀ u, Measurable (S u)) (y : I × Fin 2 → ℝ)

theorem pinned_depends (hlocal : ∀ u, Local L (S u)) (hj : J ∈ pinsets v) :
    DependsOn (fun σ => (pinned c L S hS y v J σ).toMeasure.map (read (tile c L v)))
      (↑(region c L J ∪ ring c L v) : Set Site) := by
  intro σ τ he
  refine read_eq ?_
  intro f A hf hd
  have ht := hd.mono (Finset.coe_subset.mpr (tile_free hj))
  rw [free_eq] at ht
  rw [pinned,pinned,free_eq]
  exact conditioned_local S hS y (boundary c L _)
    (fun x hx => he x (pin_collar _ _ _ _ hx)) (fun u => (hlocal u).dichotomy c _) hf ht

theorem reference_depends (c : Site) (L : ℕ) (v : Site) (J : Finset Site) :
    DependsOn (reference c L S hS y v J) (region c L J : Set Site) := by
  intro σ τ he
  have hr : read (region c L J) σ = read (region c L J) τ :=
    funext fun i => he i.val i.property
  apply Subtype.ext
  simp only [reference,referencePrior,hr]

theorem observed_subset (c : Site) (L : ℕ) (hj : J ∈ pinsets v) :
    region c L J ∪ ring c L v ⊆ ball c L v 4 := by
  refine Finset.union_subset ?_ Finset.sdiff_subset
  intro x hx
  rw [mem_ball,mem_move_box,Nat.cast_ofNat]
  have hh := (mem_move_box ..).mp ((mem_pinsets.mp hj).1 (mem_region.mp hx))
  rw [Nat.cast_ofNat] at hh
  linarith

theorem localGap_depends (hlocal : ∀ u, Local L (S u)) (hj : J ∈ pinsets v) :
    DependsOn (localGap c L S hS y v J) (ball c L v 4 : Set Site) := by
  intro σ τ he
  have ho := Finset.coe_subset.mpr (observed_subset c L hj)
  have hp := (pinned_depends S hS y hlocal hj).mono ho he
  have hr := (reference_depends S hS y c L v J).mono
    ((Finset.coe_subset.mpr Finset.subset_union_left).trans ho) he
  rw [localGap,localGap,hp,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
