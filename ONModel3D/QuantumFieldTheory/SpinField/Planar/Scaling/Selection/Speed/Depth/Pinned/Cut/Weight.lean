module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Decay.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Known.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Logarithms of the densities of finite sets of true spins. Such a
logarithm is additive across a gap of the set in one direction, up to a
reading of order one whose moments grow slowly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement (Invariant)
open Stress.Fixed.Construction.Displacement.Report
open PhaseDiagram (rotateConfig rotatePattern rotate_free rotate_weight rotatePattern_measurePreserving)
open Scaling.Equator.Window.Ramp.Budget (actual positive continuous_actual)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {K K' : Finset Site} {n m : ℕ} {j : Fin 3} {c d : ℤ}

@[expose] noncomputable def loglaw (ν : ProbabilityMeasure Ω) (U : Finset Site) : C(Ω,ℝ) :=
  ⟨fun σ => Real.log (actual ν U σ),(continuous_actual ν U).log fun σ => (positive ν U σ).ne'⟩

theorem loglaw_reads (ν : ProbabilityMeasure Ω) (U : Finset Site) : DependsOn (loglaw ν U) (U : Set Site) :=
  fun _ _ h => congrArg Real.log (actual_known ν U h)

private theorem preserved {g : Ω → Ω} (hg : MeasurePreserving g ν.toMeasure ν.toMeasure) {F : Ω → ℝ} (hF : Continuous F) :
    (∫ τ, F (g τ) ∂ν.toMeasure) = ∫ τ, F τ ∂ν.toMeasure := by
  have h := integral_map hg.aemeasurable hF.aestronglyMeasurable (μ := ν.toMeasure)
  rw [hg.map_eq] at h
  exact h.symm

private theorem continuous_law (U : Finset Site) (η : Pattern 2 U) : Continuous fun τ : Ω => conditionalDensity betaChi U τ η :=
  (continuous_conditionalDensity 2 U).comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)

theorem loglaw_move (hν : IsFreeBoundaryState betaChi ν) (v : Site) (U : Finset Site) :
    (loglaw ν U).comp (Slab.move v) = loglaw ν (move v U) := by
  ext σ
  refine congrArg Real.log ?_
  let η := LayerBridge.Exterior.read U (StatisticalMechanics.shift v σ)
  have key (τ : Ω) : conditionalDensity betaChi (move v U) τ (LayerBridge.Exterior.read (move v U) σ) =
      conditionalDensity betaChi U (StatisticalMechanics.shift v τ) η := by
    rw [conditionalDensity,conditionalDensity,← Layer.read_move,weight_move,← integral_movePattern v U]
    simp only [weight_move,η]
  refine Eq.trans ?_ (integral_congr_ae (.of_forall fun τ => (key τ).symm))
  exact (preserved ((Threshold.state_of_free hν).stationary v) (continuous_law U η)).symm

theorem loglaw_invariant (hν : IsFreeBoundaryState betaChi ν) (U : Finset Site) : Invariant (loglaw ν U) := by
  intro O σ τ h
  have hτ : τ = rotateConfig O σ := funext fun x => Subtype.ext (h x)
  subst hτ
  refine congrArg Real.log ?_
  have hp : MeasurePreserving (rotateConfig O) ν.toMeasure ν.toMeasure :=
    ⟨(rotateConfig O).measurable,congrArg ProbabilityMeasure.toMeasure (rotate_free O hν)⟩
  let η := LayerBridge.Exterior.read U σ
  have key (ω : Ω) : conditionalDensity betaChi U (rotateConfig O ω) (rotatePattern O U η) = conditionalDensity betaChi U ω η := by
    have hi := (rotatePattern_measurePreserving O U).integral_comp (rotatePattern O U).measurableEmbedding
      (weight betaChi U (O ∘ fun x => (ω x).val))
    change weight betaChi U (O ∘ fun x => (ω x).val) _ / (∫ ξ, weight betaChi U (O ∘ fun x => (ω x).val) ξ ∂reference 2 U) = _
    rw [← hi]
    simp only [rotate_weight]
    rfl
  change (∫ ω, conditionalDensity betaChi U ω (rotatePattern O U η) ∂ν.toMeasure) =
    ∫ ω, conditionalDensity betaChi U ω η ∂ν.toMeasure
  rw [← preserved hp (continuous_law U _)]
  exact integral_congr_ae (.of_forall key)

/-- Finite unions of at most n rectangles. -/
@[expose] def Boxes (n : ℕ) (K : Finset Site) : Prop := ∃ Q : Finset (Site × Site), Q.card ≤ n ∧ K = Q.biUnion Layer.rect

@[expose] def low (j : Fin 3) (d : ℤ) (K : Finset Site) : Finset Site := K.filter fun x => x j ≤ d
@[expose] def high (j : Fin 3) (c : ℤ) (K : Finset Site) : Finset Site := K.filter fun x => c ≤ x j

theorem mem_low {x : Site} : x ∈ low j d K ↔ x ∈ K ∧ x j ≤ d := mem_filter

theorem mem_high {x : Site} : x ∈ high j c K ↔ x ∈ K ∧ c ≤ x j := mem_filter

theorem low_subset (j : Fin 3) (d : ℤ) (K : Finset Site) : low j d K ⊆ K := filter_subset ..

theorem high_subset (j : Fin 3) (c : ℤ) (K : Finset Site) : high j c K ⊆ K := filter_subset ..

theorem mem_rect {e : Site × Site} {x : Site} : x ∈ Layer.rect e ↔ ∀ i, e.1 i ≤ x i ∧ x i ≤ e.2 i := by
  simp only [Layer.rect,Fintype.mem_piFinset,mem_Icc]

theorem Boxes.union (h : Boxes n K) (h' : Boxes m K') : Boxes (n+m) (K ∪ K') := by
  classical
  obtain ⟨Q,hQ,rfl⟩ := h
  obtain ⟨Q',hQ',rfl⟩ := h'
  exact ⟨Q ∪ Q',(card_union_le _ _).trans (add_le_add hQ hQ'),union_biUnion.symm⟩

theorem Boxes.mono (h : Boxes n K) (hn : n ≤ m) : Boxes m K := h.imp fun _ h => ⟨h.1.trans hn,h.2⟩

private theorem Boxes.image (h : Boxes n K) (p : Site → Prop) [DecidablePred p] (f : Site × Site → Site × Site)
    (hf : ∀ e x, x ∈ Layer.rect (f e) ↔ x ∈ Layer.rect e ∧ p x) : Boxes n (K.filter p) := by
  classical
  obtain ⟨Q,hQ,rfl⟩ := h
  refine ⟨Q.image f,card_image_le.trans hQ,?_⟩
  ext x
  simp only [mem_filter,mem_biUnion,mem_image]
  constructor
  · rintro ⟨⟨e,he,hx⟩,hp⟩
    exact ⟨f e,⟨e,he,rfl⟩,(hf e x).mpr ⟨hx,hp⟩⟩
  · rintro ⟨_,⟨e,he,rfl⟩,hx⟩
    exact ⟨⟨e,he,((hf e x).mp hx).1⟩,((hf e x).mp hx).2⟩

theorem Boxes.low (h : Boxes n K) (j : Fin 3) (d : ℤ) : Boxes n (low j d K) := by
  refine h.image _ (fun e => (e.1,Function.update e.2 j (min (e.2 j) d))) fun e x => ?_
  simp only [mem_rect]
  constructor
  · intro hx
    have hj := (hx j).2
    rw [Function.update_self,le_min_iff] at hj
    refine ⟨fun i => ⟨(hx i).1,?_⟩,hj.2⟩
    by_cases hi : i = j
    · exact hi ▸ hj.1
    · have := (hx i).2
      rwa [Function.update_of_ne hi] at this
  · rintro ⟨hx,hd⟩ i
    refine ⟨(hx i).1,?_⟩
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      exact le_min (hx i).2 hd
    · rw [Function.update_of_ne hi]
      exact (hx i).2

theorem Boxes.high (h : Boxes n K) (j : Fin 3) (c : ℤ) : Boxes n (high j c K) := by
  refine h.image _ (fun e => (Function.update e.1 j (max (e.1 j) c),e.2)) fun e x => ?_
  simp only [mem_rect]
  constructor
  · intro hx
    have hj := (hx j).1
    rw [Function.update_self,max_le_iff] at hj
    refine ⟨fun i => ⟨?_,(hx i).2⟩,hj.2⟩
    by_cases hi : i = j
    · exact hi ▸ hj.1
    · have := (hx i).1
      rwa [Function.update_of_ne hi] at this
  · rintro ⟨hx,hd⟩ i
    refine ⟨?_,(hx i).2⟩
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      exact max_le (hx i).1 hd
    · rw [Function.update_of_ne hi]
      exact (hx i).1

/-- Defect of additivity across the band from c to d. -/
@[expose] noncomputable def slit (ν : ProbabilityMeasure Ω) (j : Fin 3) (c d : ℤ) (K : Finset Site) : C(Ω,ℝ) :=
  loglaw ν K - loglaw ν (low j d K) - loglaw ν (high j c K) + loglaw ν (low j d (high j c K))

theorem slit_grows (hν : IsFreeBoundaryState betaChi ν) (M : ℕ) : ∃ B : ℕ, 1 ≤ B ∧ ∀ (r : ℕ), 1 ≤ r →
    ∀ (K : Finset Site) (j : Fin 3) (c d : ℤ), Boxes 200 K → K ⊆ box (M*r) → c+r ≤ d → Grows ν B (slit ν j c d K) := by
  obtain ⟨B,hB,h⟩ := info_moment hν M
  refine ⟨B,hB,fun r hr K j c d hQ hK hc k hk => ?_⟩
  let J := low j d (high j c K)
  let A := K.filter fun x => x j < c
  let C := K.filter fun x => d < x j
  have h₁ : J ∪ C = high j c K := by
    ext x
    simp only [J,C,mem_low,mem_high,mem_union,mem_filter]
    grind
  have h₂ : J ∪ C ∪ A = K := by
    rw [h₁]
    ext x
    simp only [A,mem_high,mem_union,mem_filter]
    grind
  have h₃ : J ∪ A = low j d K := by
    ext x
    simp only [J,A,mem_low,mem_high,mem_union,mem_filter]
    grind
  have he (σ : Ω) : slit ν j c d K σ = info ν J C A σ := by
    rw [info,Real.log_div (known_pos ..).ne' (known_pos ..).ne',log_known,log_known,h₂,h₁,h₃]
    change Real.log _ - Real.log _ - Real.log _ + Real.log _ = _
    ring
  simp only [he]
  let z : Site := Function.update 0 j (min (c-1) (M*r) - M*r)
  have hz : z j = min (c-1) (M*r) - M*r := Function.update_self ..
  have hz' {i : Fin 3} (hi : i ≠ j) : z i = 0 := Function.update_of_ne hi ..
  have hb {x : Site} (hx : x ∈ K) (i : Fin 3) : -((M*r : ℕ):ℤ) ≤ x i ∧ x i ≤ (M*r : ℕ) := (mem_box_iff.mp (hK hx)) i
  refine h k hk z J A C (M*r) r hr le_rfl ((hQ.high j c).low j d) (fun x hx => ?_) ?_ ?_
  · obtain ⟨hx,hj⟩ := mem_filter.mp hx
    rw [← add_sub_cancel z x,mem_move,mem_box_iff]
    intro i
    have := hb hx i
    push_cast at this ⊢
    rw [Pi.sub_apply]
    by_cases hi : i = j
    · subst hi
      rw [hz]
      omega
    · rw [hz' hi]
      omega
  · refine disjoint_left.mpr fun x hx hm => ?_
    obtain ⟨hx,hj⟩ := mem_filter.mp hx
    rw [← add_sub_cancel z x,mem_move,mem_box_iff] at hm
    have := hm j
    rw [Pi.sub_apply,hz] at this
    push_cast at this
    omega
  · refine disjoint_left.mpr fun x hx hm => ?_
    have h₄ := (mem_filter.mp (mem_filter.mp hx).1).2
    have h₅ := (mem_filter.mp hm).2
    omega

theorem slit_reads (ν : ProbabilityMeasure Ω) (j : Fin 3) (c d : ℤ) (K : Finset Site) : DependsOn (slit ν j c d K) (K : Set Site) := by
  intro σ τ h
  have key {U : Finset Site} (hU : U ⊆ K) : loglaw ν U σ = loglaw ν U τ := loglaw_reads ν U fun x hx => h x (hU hx)
  have h₁ : low j d (high j c K) ⊆ K := (low_subset ..).trans (high_subset ..)
  change loglaw ν _ σ - loglaw ν _ σ - loglaw ν _ σ + loglaw ν _ σ = loglaw ν _ τ - loglaw ν _ τ - loglaw ν _ τ + loglaw ν _ τ
  rw [key (Subset.refl K),key (low_subset ..),key (high_subset ..),key h₁]

theorem slit_invariant (hν : IsFreeBoundaryState betaChi ν) (j : Fin 3) (c d : ℤ) (K : Finset Site) : Invariant (slit ν j c d K) := by
  intro O σ τ h
  change loglaw ν _ τ - loglaw ν _ τ - loglaw ν _ τ + loglaw ν _ τ = loglaw ν _ σ - loglaw ν _ σ - loglaw ν _ σ + loglaw ν _ σ
  simp only [loglaw_invariant hν _ O σ τ h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
