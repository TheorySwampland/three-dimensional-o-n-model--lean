module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Move

/-! At configurations with distinct shadows on one axis the ordinary labels may be read at
arbitrary lattice sites tending to the given points. This is the compactness step in the lower
bound of the constant coefficient of the null-direction polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ι : Type} {l : Filter ι} {R : ι → ℕ} {n : ℕ} {p : Fin n → Space}
  {x : ι → Fin n → Site} {a : Fin 3}

/-- Move one of the ordinary labels in the row to the corner. -/
theorem row_corner_step (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (ha : ∀ k k', k ≠ k' → p k a ≠ p k' a) (hR : Tendsto R l atTop)
    (hx : ∀ k, Tendsto (fun t => point (R t) (x t k)) l (𝓝 (p k))) (s : Fin n → Bool) (k : Fin n) :
    Tendsto (fun t => mean i j ν (R t) (row (fun k => (false,s k)) (x t)) -
      mean i j ν (R t) (row (fun k => (false,s k)) (Function.update (x t) k (corner (R t) (p k)))))
      l (𝓝 0) := by
  let K : Fin n → Bool × Bool := fun k => (false,s k)
  obtain ⟨r,hr,h1,h2⟩ := exists_scale p ha
  let W (t : ι) := ((List.finRange n).erase k).map fun k' => mark ((K k').1,(K k').2,x t k')
  have hW : ∀ᶠ t in l, (W t).length ≤ n ∧ Spread r (‖p‖ + r) 1 (R t) (W t) ∧
      ∀ d ∈ W t, ∀ z ∈ d.region, 2 * r * R t ≤ |(z a : ℝ) - p k a * R t| := by
    have h3 : ∀ᶠ t in l, ∀ k, ‖point (R t) (x t k) - p k‖ ≤ r := eventually_all.mpr
      fun k => (tendsto_iff_norm_sub_tendsto_zero.mp (hx k)).eventually_le_const hr
    filter_upwards [hR.eventually (eventually_ge_atTop 1),h3] with t ht h4
    have hr' : (0:ℝ) < R t := by exact_mod_cast ht
    refine ⟨?_,(row_spread (K := K) ht h4 fun u v huv => (h1 u v huv).dist.le).sublist ?_,
      fun d hd z hz => ?_⟩
    · simp only [W,List.length_map]
      exact List.length_erase_le.trans (by simp)
    · rw [row,List.ofFn_eq_map]
      exact List.erase_sublist.map _
    · obtain ⟨k',hk',rfl⟩ := List.mem_map.mp hd
      have h5 := ((List.nodup_finRange n).mem_erase_iff.mp hk').1
      rw [mark_region hz]
      change 2 * r * R t ≤ |(x t k' a : ℝ) - _|
      have h6 := site_coord ht (h4 k') a
      have h7 : 4 * r * R t < |p k' a * R t - p k a * R t| := by
        rw [← sub_mul,abs_mul,Nat.abs_cast]
        exact mul_lt_mul_of_pos_right (h2 k' k h5) hr'
      have h8 := abs_sub_le (p k' a * R t) (x t k' a) (p k a * R t)
      rw [abs_sub_comm (p k' a * R t) (x t k' a : ℝ)] at h8
      linarith [mul_pos hr hr']
  refine (jump_limit h hij hf hR (hx k) (point_corner_limit hR (p k)) (s k) hr hW).congr
    fun t => ?_
  rw [mean_perm (row_perm K (x t) k),mean_perm (row_perm K (Function.update (x t) k _) k)]
  simp only [Function.update_self]
  congr 2
  congr 1
  refine List.map_congr_left fun k' hk' => ?_
  rw [Function.update_of_ne (((List.nodup_finRange n).mem_erase_iff.mp hk').1)]

/-- Move every ordinary label to its corner. -/
theorem row_corner_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (ha : ∀ k k', k ≠ k' → p k a ≠ p k' a) (hR : Tendsto R l atTop)
    (hx : ∀ k, Tendsto (fun t => point (R t) (x t k)) l (𝓝 (p k))) (s : Fin n → Bool) :
    Tendsto (fun t => mean i j ν (R t) (row (fun k => (false,s k)) (x t)) -
      read i j ν (List.ofFn fun k => Piece.spot (s k) (p k)) (R t)) l (𝓝 0) := by
  let y (U : Finset (Fin n)) (t : ι) := U.piecewise (fun k => corner (R t) (p k)) (x t)
  have hy (U : Finset (Fin n)) (k : Fin n) :
      Tendsto (fun t => point (R t) (y U t k)) l (𝓝 (p k)) := by
    by_cases hk : k ∈ U
    · simp only [y,Finset.piecewise_eq_of_mem _ _ _ hk]
      exact point_corner_limit hR _
    · simp only [y,Finset.piecewise_eq_of_notMem _ _ _ hk]
      exact hx k
  have h1 (U : Finset (Fin n)) : Tendsto (fun t => mean i j ν (R t) (row (fun k => (false,s k)) (x t)) -
      mean i j ν (R t) (row (fun k => (false,s k)) (y U t))) l (𝓝 0) := by
    induction U using Finset.induction_on with
    | empty =>
      simp [y]
      exact tendsto_const_nhds
    | insert k U _ ih =>
      have h2 := ih.add (row_corner_step h hij hf ha hR (hy U) s k)
      simpa only [y,Finset.piecewise_insert,add_zero,sub_add_sub_cancel] using h2
  simpa only [y,Finset.piecewise_univ,read,List.map_ofFn,row,Function.comp_def,Piece.atom,mark,Atom.site,
    Bool.false_eq_true,ite_false] using h1 Finset.univ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
