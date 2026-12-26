module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Bound

/-! Tables with one moving magnetic label. After contracting it, all the
remaining positions are fixed. This gives a common bound on the tails of every
low-order contraction, and a common positive lower bound for ordinary even tails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n R : ℕ} {p q : Fin n → Space} {k : Fin n} {s D : Finset (Fin n)}
  {f : Fin n → Fin N → ℝ} {κ Λ : ℝ}

/-- Physical corners of a row of points. -/
def corners (R : ℕ) (p : Fin n → Space) (l : Fin n) := corner R (p l)

def Fixed (k : Fin n) (p q : Fin n → Space) := ∀ l, l ≠ k → q l = p l

def atPoints (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (f : Fin n → Fin N → ℝ) (p : Fin n → Space) (s D : Finset (Fin n)) :=
  Circle.word i j ν R f (corners R p) s D

theorem Fixed.word (h : Fixed k p q) (hk : k ∉ s) (hD : D ⊆ s) :
    atPoints i j ν R f q s D = atPoints i j ν R f p s D := by
  rw [atPoints,atPoints,← mean_labels _ _ _ _ _ _ hD,← mean_labels _ _ _ _ _ _ hD]
  congr 1
  refine List.map_congr_left fun l hl => ?_
  rw [corners,h l (fun he => hk (he ▸ Finset.mem_toList.mp hl))]
  rfl

theorem corners_scattered (hp : Function.Injective p) :
    ∃ κ Λ : ℝ, 0 < κ ∧ ∀ᶠ R in atTop, Scattered κ Λ R (corners R p) := by
  obtain ⟨r,hr,hs⟩ := exists_separation hp
  refine ⟨r,‖p‖ + r,hr,?_⟩
  filter_upwards [spots_near p 0 hr] with R hR
  have hc (k) : ‖point R (corners R p k) - p k‖ ≤ r := by simpa [spots,corners] using hR.2 k
  refine ⟨fun k => site_norm hR.1 (by
    linarith [hc k,norm_le_pi_norm p k,norm_le_norm_sub_add (point R (corners R p k)) (p k)]),
    fun k l hkl => dist_lower hR.1 ?_⟩
  have h1 := hc k
  rw [norm_sub_rev] at h1
  linarith [hc l,hs k l hkl,norm_sub_le_norm_sub_add_norm_sub (p k) (point R (corners R p k)) (p l),
    norm_sub_le_norm_sub_add_norm_sub (point R (corners R p k)) (point R (corners R p l)) (p l)]

theorem Context.tail_bound (H : Context i j β ν) (hp : Function.Injective p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (f : Fin n → Fin N → ℝ) (s D : Finset (Fin n)),
      Admissible i f D → D ⊆ s → atPoints i j ν R f p s D ≤ C := by
  obtain ⟨κ,Λ,hκ,h1⟩ := corners_scattered hp
  obtain ⟨C,hC,h2⟩ := H.word_bound n κ Λ hκ
  refine ⟨C,hC,?_⟩
  filter_upwards [h1,h2] with R h3 h4 f s D hf hD
  exact (le_abs_self _).trans (h4 _ f s D hD hf (fun k _ => h3.1 k)
    (fun k _ l _ => h3.2 k l))

theorem Context.tail_floor (H : Context i j β ν) (hp : Function.Injective p)
    (hf : ∀ l, ∑ a ∈ Finset.univ.erase i, f l a ^ 2 ≤ 1)
    (hpos : ∀ k l, k ≠ l → 0 < skew i (f k) (f l)) (hs : Even s.card) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, c ≤ atPoints i j ν R f p s ∅ := by
  let e := s.equivFin.symm
  have hin : Function.Injective (number e p) := hp.comp (Subtype.val_injective.comp e.injective)
  obtain ⟨κ,Λ,hκ,h1⟩ := corners_scattered hin
  obtain ⟨c,hc,h2⟩ := scattered_floor H.state H.ne H.free _ (number e f) κ Λ hs hκ
    (fun l => hf _) (fun k l hkl => hpos _ _ (fun h => hkl (e.injective (Subtype.ext h))))
  refine ⟨c,hc,?_⟩
  filter_upwards [h1,h2] with R h3 h4
  have he : doubles (flags e ∅) = ∅ := by simp [doubles,flags]
  unfold atPoints corners
  rw [← mean_labels _ _ _ _ _ _ (Finset.empty_subset s),
    ← mean_perm (number_perm e f p ∅ R),position,mean_row,he]
  exact h4 _ h3


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
