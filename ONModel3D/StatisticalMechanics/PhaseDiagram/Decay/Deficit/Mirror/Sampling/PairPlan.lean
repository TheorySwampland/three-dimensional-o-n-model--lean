module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling.Pair

/-! A signed insertion of all retained coarse pairs along one projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling

open Finset

open Resample (Chart pinned Residue)
open Box (ends)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {l d J u : ℕ} {C Y X s : ℝ} {v : Normal}

variable {S : Finset (Fin n)} {L V : ↥S → ℤ} {G : ℕ}

def pairCost (A : Layout B f) (K u G : ℕ) (b : ℝ) (r : Fin n → Fin B) (t : Fin n) :=
  (b * Insert.mass K u) *
    (b * Insert.mass K u * (Source.gain * (8*A.w (r t)*K:ℕ) / G) ^ u)

def pairBonus (A : Layout B f) (K l d u G m : ℕ) (b : ℝ)
    (r : Fin n → Fin B) (S : Finset (Fin n)) :=
  (l:ℝ)^(5*(2*m)) * Fee.gain l d (b^#S) (∏ t : ↥S, pairCost A K u G b r t)

theorem pair_offer (h : A.Good g W R k K ε b) (hr : IsReflectionPositiveState ν.toMeasure)
    (hg : 1 ≤ g) (hρ : ⌊(W:ℝ)/(l:ℝ)^20⌋₊ ≤ g)
    (hs : ∀ t ∈ S, Sum.inr t ∈ D) (hne : S.Nonempty)
    (hu : 1 ≤ u) (hK : 2*u ≤ K) (hv : Cumulant.Model.IsFace v)
    (hsize : Source.gain * (8*W*K:ℕ) ≤ (G:ℝ)) (hp : 0 < G)
    (hsmall : 2*⌊(W:ℝ)/(l:ℝ)^20⌋₊ ≤ G)
    (hz : z ∈ coarseBases A K W r ξ D S)
    (hc : Clear (pair f (S := S)) (ends D) (pairs f S)
      (place A.p (A.w ∘ r) z) v L V (fun _ => G) ⌊(W:ℝ)/(l:ℝ)^20⌋₊)
    (hx : pairBonus A K l d u G #D b r S ≤ X) :
    Nonempty (Test.Offer A g W l d r D (coarse A K S) (right f S) (pairs f S) X z) := by
  let w := fun t : ↥S => A.w (r t)
  let rule := Insert.coarseRule h.shift (show u ≤ K by omega) w (fun _ => G)
  let M := Sheet.coarse h.shift (show u ≤ K by omega) w (fun _ => G)
  let o := zero rule (fun _ => mem_Icc.2 (by omega))
  refine ⟨⟨rule,M,o,pair f,v,L,V,b^#S,rfl,fun _ => rfl,coarse_reset hz,?_,?_,hx⟩⟩
  · have h₀ := (Resample.pinned_mem.1 (Chart.mem_bases.1 hz).1).1
    have hc' : Clear (pair f (S := S)) (ends D) (pairs f S)
        (place A.p (A.w ∘ r) z) v L V M.gap ⌊(W:ℝ)/(l:ℝ)^20⌋₊ := hc
    refine hc'.plan hr ?_ ?_ ?_ subset_union_right pair_disjoint ?_
      (fun _ ha => mem_pairs.1 ha) (fun x => pair_move hz x.val)
      (fun x a _ => pair_fixed K x.val a) ?_ hg ?_ hv (fun _ => hu) ?_
      (fun _ => hp) (fun _ => hsmall) ?_ (pair_wide h hg hρ hz hs)
    · exact congrArg (place A.p (A.w ∘ r)) (coarse_reset hz)
    · obtain ⟨t,ht⟩ := hne
      exact ⟨(Sum.inr t,true),mem_pairs.2 ⟨⟨t,ht⟩,mem_pair.2 rfl⟩⟩
    · intro a ha
      obtain ⟨t,ht⟩ := mem_pairs.1 ha
      apply mem_over.2
      rw [mem_pair.1 ht]
      exact hs _ t.2
    · intro t
      exact .inr ⟨fun _ ha => mem_pairs.2 ⟨t,ha⟩,⟨_,_,rfl⟩,_,Insert.coarse_split h.shift hu hK w _ t⟩
    · intro x
      exact plane (Box.gap h (pair_domain hz hs x.val (Fintype.mem_piFinset.1 x.property))) hρ
    · intro a ha
      obtain ⟨hD,hH⟩ := mem_sdiff.1 ha
      simpa only [mem_union, or_iff_left hH] using Box.gap h h₀ a hD
    · intro t
      apply le_trans _ hsize
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2
        (Nat.mul_le_mul_right K (Nat.mul_le_mul_left 8 (h.layers.depth _).2)))
        (by unfold Source.gain; positivity)
    · intro t x hx
      have h₁ := node_axis_mem (K := K) (w t) hx
      rw [axis_smul] at h₁
      exact h₁
  · unfold Bundle.mass
    have he : (b:ℝ)^#S = ∏ _t : ↥S, b := by simp
    rw [he]
    exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) fun _ _ => h.shift.bound

theorem pair_selected (hs : Rough.Scales g W R s) (h : A.Good g W R k K ε b)
    (he : 0 ≤ ε) (hr : IsReflectionPositiveState ν.toMeasure)
    (hI : Block.Input i j ν l W g C Y) (hS : Fee.Input i j ν l J W Y)
    (hj : Merge.Levels ((l:ℝ)^20) (W:ℝ) J)
    (hn : 1 ≤ l) (hd : 4 * #D ≤ d) (hd' : d ≤ l) (hρ : ⌊(W:ℝ)/(l:ℝ)^20⌋₊ ≤ g)
    (ht : ∀ t ∈ S, Sum.inr t ∈ D) (hne : S.Nonempty)
    (hu : 1 ≤ u) (hK : 2*u ≤ K) (hv : Cumulant.Model.IsFace v)
    (hsize : Source.gain * (8*W*K:ℕ) ≤ (G:ℝ)) (hp : 0 < G)
    (hsmall : 2*⌊(W:ℝ)/(l:ℝ)^20⌋₊ ≤ G)
    (hc : ∀ z ∈ coarseBases A K W r ξ D S, (∏ a ∈ D, A.coeff r a (z a)) ≠ 0 →
      Clear (pair f (S := S)) (ends D) (pairs f S)
        (place A.p (A.w ∘ r) z) v L V (fun _ => G) ⌊(W:ℝ)/(l:ℝ)^20⌋₊)
    (hx₀ : 0 ≤ X) (hx : pairBonus A K l d u G #D b r S ≤ X) :
    |Resample.slice A i j ν R K W r D ξ| ≤ X * Test.charge i j ν R l W C Y b s ε #D ^ #D := by
  have ha : Test.Front (pairs f S) := by
    intro a ha
    obtain ⟨t,ht⟩ := mem_pairs.1 ha
    simp [mem_pair,right_apply] at ht
  exact Test.selected hs h he hr hI hS hj hn hd hd' ha hx₀
    (coarse_valid h ht r ξ) (coarse_residue h hs.w_one r ξ D S)
    fun z hz hvol => pair_offer h hr hs.g_one hρ ht hne hu hK hv hsize hp hsmall hz
      (hc z hz hvol) hx

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sampling
end
