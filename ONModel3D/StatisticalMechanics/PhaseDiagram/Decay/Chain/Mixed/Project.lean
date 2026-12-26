module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Split

/-! Project mixed rows with at most two doubled sites to a sum of planar rows. The
projection is entrywise before summing over the sites of a magnetic window. -/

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
  {n R : ℕ} {b : Fin n → Bool} {f : Fin N → ℝ} {g : Fin n → Fin N → ℝ}
  {p : Fin n → Space} {x : Fin n → Site}

/-- Indices carrying a double label. -/
def doubles (b : Fin n → Bool) := Finset.univ.filter fun k => b k

/-- The ordered list at the sites of the row. -/
def row (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (x : Fin n → Site) :=
  List.ofFn fun k => Label.mk (b k) (g k) (x k)

/-- The same list at the corners approximating `p`. -/
def position (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (p : Fin n → Space) (R : ℕ) :=
  row b g fun k => corner R (p k)

theorem row_labels (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (x : Fin n → Site) :
    (row b g x).Perm (labels g x Finset.univ (doubles b)) := by
  have h1 : (List.finRange n).Perm (Finset.univ : Finset (Fin n)).toList :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr fun k => by simp
  rw [row,List.ofFn_eq_map,labels]
  exact (h1.map _).trans (List.Perm.of_eq (List.map_congr_left fun k _ => by simp [doubles]))

theorem mean_row (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (x : Fin n → Site) :
    mean i j ν R (row b g x) = Circle.word i j ν R g x Finset.univ (doubles b) := by
  rw [mean_perm (row_labels _ _ _),mean_labels _ _ _ _ _ _ (Finset.subset_univ _)]

theorem row_projection (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hb : (doubles b).card ≤ 2) (hg : Admissible i g (doubles b)) (x : Fin n → Site) :
    |mean i j ν R (row b g x)| ≤ ∑ c : Fin n → Bool, (√2) ^ (Finset.univ \ doubles b).card *
      Chain.mean i j ν R (Chain.row (fun k => (b k,c k)) x) := by
  rw [mean_row,abs_of_nonneg (Circle.word_nonneg h hij hg.1 (Growth.double_pos h hij R).le _ _ _)]
  refine (Duration.word_le_planar h hij hg.1 (Duration.canSign_two hg.2 hb) R
    (Growth.double_pos h hij R).le x).trans_eq (Finset.sum_congr rfl fun c _ => ?_)
  rw [Duration.planar_eq hij ν R c x (Finset.subset_univ _)]
  congr 1
  refine Chain.mean_perm ?_ R
  rw [Chain.row,List.ofFn_eq_map]
  have h1 : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr fun k => by simp
  refine (h1.map _).trans (List.Perm.of_eq (List.map_congr_left fun k _ => ?_))
  simp [Duration.signedAtom,doubles,mark,Atom.site]

theorem doubles_cons (b : Fin n → Bool) :
    (doubles (Fin.cons false b : Fin (n+1) → Bool)).card = (doubles b).card := by
  have h1 {m : ℕ} (d : Fin m → Bool) :
      (doubles d).card = ∑ k, if d k then (1:ℕ) else 0 := by simp [doubles,Finset.sum_boole]
  rw [h1,h1,Fin.sum_univ_succ]
  simp

theorem admissible_cons (hg : Admissible i g (doubles b))
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) :
    Admissible i (Fin.cons f g : Fin (n+1) → Fin N → ℝ) (doubles (Fin.cons false b)) := by
  constructor
  · exact fun k => Fin.cases hf (fun k => hg.1 k) k
  · intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [doubles]
    · simp only [doubles,Finset.mem_filter,Fin.cons_succ]
      exact fun h => hg.2 k (Finset.mem_filter.mpr ⟨Finset.mem_univ k,h.2⟩)

theorem position_table (hg : Admissible i g (doubles b)) (hp : Function.Injective p) :
    Located i p (position b g p) := by
  obtain ⟨r,hr,hs⟩ := exists_separation hp
  refine ⟨r,‖p‖ + r,n,hr,?_⟩
  filter_upwards [spots_near p 0 hr] with R hR
  have hc (k) : ‖point R (corner R (p k)) - p k‖ ≤ r := by simpa [spots] using hR.2 k
  have h1 := row_spread (K := fun k => (b k,true)) hR.1 hc hs
  refine ⟨by simp [position,row],?_,?_⟩
  · refine (table_labels g hg (fun k _ => ?_) (fun k _ l _ hkl => ?_)).perm
      (row_labels b g (fun k => corner R (p k))).symm
    · exact (h1.bounded _ (List.mem_ofFn.mpr ⟨k,rfl⟩)).2 _ (mem_mark _)
    · have h2 := List.pairwise_ofFn.mp h1.apart
      rcases lt_or_gt_of_ne hkl with ha | ha
      · exact h2 ha _ (mem_mark _) _ (mem_mark _)
      · rw [dist_comm]
        exact h2 ha _ (mem_mark _) _ (mem_mark _)
  · intro d hd
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hd
    exact ⟨k,rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
