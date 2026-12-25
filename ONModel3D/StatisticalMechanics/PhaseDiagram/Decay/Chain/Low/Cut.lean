module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Gap

/-! The cost of opening a gap in a repeated coordinate projection. The reflection
semigroup moves a whole set of labels along the common face diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {p : Fin n → Space} {b : Fin 3} {z : ℝ}

open QFTInfra.LatticeMaximalCorrelation (Normal)

/-- The partition of an ordinary row at a fixed cut. -/
theorem upperStep_row (m : Normal) (z : ℝ) (b : Fin 3) (p : Fin n → Space)
    (c : Fin n → Bool) (x : Fin n → Site) :
    ∃ V W : List Atom, (V ++ W).Perm (row (fun k => (false,c k)) x) ∧
      (∀ d ∈ V, ∀ u ∈ d.region, ∃ k, u = x k ∧ beam b (p k) < z) ∧
      (∀ d ∈ W, ∀ u ∈ d.region, ∃ k, u = x k ∧ ¬ beam b (p k) < z) ∧
      ∀ s : ℕ, (V ++ W.map (Atom.push ((s:ℤ) • m.v + ·))).Perm
        (row (fun k => (false,c k)) (upperStep m z b p x s)) := by
  let low (k) := decide (beam b (p k) < z)
  let U := (List.finRange n).filter low
  let T := (List.finRange n).filter (fun k => !low k)
  let A (x : Fin n → Site) (k : Fin n) := Atom.site (c k) (x k)
  have h1 (x : Fin n → Site) : (U.map (A x) ++ T.map (A x)).Perm (row (fun k => (false,c k)) x) := by
    rw [row,List.ofFn_eq_map,← List.map_append]
    exact (List.filter_append_perm low _).map _
  refine ⟨U.map (A x),T.map (A x),h1 x,?_,?_,fun s => ?_⟩
  · intro d hd u hu
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    exact ⟨k,Finset.mem_singleton.mp (Finsupp.support_single_subset hu),
      of_decide_eq_true (List.mem_filter.mp hk).2⟩
  · intro d hd u hu
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    refine ⟨k,Finset.mem_singleton.mp (Finsupp.support_single_subset hu),?_⟩
    simpa [low] using (List.mem_filter.mp hk).2
  rw [List.map_map]
  apply List.Perm.trans _ (h1 (upperStep m z b p x s))
  refine List.Perm.of_eq (congrArg₂ (· ++ ·) (List.map_congr_left fun k hk => ?_)
    (List.map_congr_left fun k hk => ?_))
  · have hk' : beam b (p k) < z := of_decide_eq_true (List.mem_filter.mp hk).2
    simp [A,upperStep,hk']
  · have hk' : ¬ beam b (p k) < z := by simpa [low] using (List.mem_filter.mp hk).2
    simp [A,upperStep,hk',Atom.site,Atom.push]

/-- For a fixed cut, the price of a translation by `δ R` steps is at most `M δ`. -/
theorem upperStep_cost (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    {ι : Type} {l : Filter ι} {R : ι → ℕ} {x : ι → Fin n → Site}
    (hR : Tendsto R l atTop) (hx : ∀ k, Tendsto (fun t => point (R t) (x t k)) l (𝓝 (p k)))
    (hp : Function.Injective p) (hz : ∀ k, beam b (p k) ≠ z)
    (m : Normal) (hm : ∀ u : Site, m.ht u = u 0 + u b) (c : Fin n → Bool) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in l, ∀ δ : ℝ, 0 < δ →
      |mean i j ν (R t) (row (fun k => (false,c k)) (upperStep m z b p (x t) ⌊δ * R t⌋₊)) -
        mean i j ν (R t) (row (fun k => (false,c k)) (x t))| ≤ M * δ := by
  obtain ⟨d,hd,hd'⟩ := exists_lower (fun q : Fin n × Fin n => ‖p q.1 - p q.2‖)
    (fun q => q.1 ≠ q.2) fun q hq => norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne hq))
  obtain ⟨g,hg,hg'⟩ := exists_lower (fun k => |beam b (p k) - z|)
    (fun _ => True) fun k _ => abs_pos.mpr (sub_ne_zero.mpr (hz k))
  let L := max (‖p‖ + d / 4) (|z| + 1)
  have hL : |z| + 1 ≤ L := le_max_right _ _
  obtain ⟨M,R₀,hM,h1⟩ := word_slide (hf.bounded h hij) h n
    (show 0 < d / 4 by positivity) (show 0 < g / 2 by positivity)
    (show 0 ≤ L by positivity) 1
  have h2 : ∀ᶠ t in l, ∀ k, ‖point (R t) (x t k) - p k‖ ≤ d / 4 :=
    eventually_all.mpr fun k => (tendsto_iff_norm_sub_tendsto_zero.mp (hx k)).eventually_le_const
      (by positivity)
  have h3 : ∀ᶠ t in l, ∀ k, |(m.ht (x t k) : ℝ) / R t - beam b (p k)| < g / 4 := by
    refine eventually_all.mpr fun k => ?_
    have hu (a : Fin 3) : Tendsto (fun t => point (R t) (x t k) a) l (𝓝 (p k a)) :=
      ((EuclideanSpace.proj a).continuous.tendsto _).comp (hx k)
    simpa only [Real.dist_eq,Tensor.point_apply,beam,hm,Int.cast_add,add_div] using
      Metric.tendsto_nhds.mp ((hu 0).add (hu b)) (g / 4) (by positivity)
  have h4 : Tendsto (fun t => (pane (z/2) (R t) : ℝ) / R t) l (𝓝 z) := by
    simpa only [show 2 * (z/2) = z by ring] using pane_limit hR (z/2)
  refine ⟨M,hM,?_⟩
  filter_upwards [hR.eventually (eventually_ge_atTop R₀),hR.eventually (eventually_ge_atTop 1),
    h2,h3,Metric.tendsto_nhds.mp h4 (g / 4) (by positivity),
    h4.abs.eventually_lt_const (show |z| < 3 * L by linarith [abs_nonneg z])]
      with t hR₀ hR₁ h5 h6 h7 h8 δ hδ
  have hr : (0:ℝ) < R t := by exact_mod_cast hR₁
  rw [Real.dist_eq,abs_lt] at h7
  rw [abs_div,Nat.abs_cast,div_lt_iff₀ hr] at h8
  obtain ⟨V,W,hv,hV,hW,he⟩ := upperStep_row m z b p c (x t)
  have hs : Spread (d / 4) L 1 (R t) (V ++ W) := by
    refine ((row_spread (K := fun k => (false,c k)) hR₁ h5 fun k l hkl => ?_).mono
      le_rfl (le_max_left _ _)).perm hv.symm
    have h9 : d ≤ ‖p k - p l‖ := hd' (k,l) hkl
    linarith
  have hn : V.length + W.length = n := by simpa [row] using hv.length_eq
  rw [mean_perm (he _).symm,mean_perm hv.symm]
  refine (h1 _ hR₀ m V W _ _ (by omega) (by omega) hs.left hs.right h8.le ?_ ?_).trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr (Nat.floor_le (by positivity))) hM.le)
  · intro d hd u hu
    obtain ⟨k,rfl,hk⟩ := hV d hd u hu
    have h9 := hg' k trivial
    rw [abs_of_neg (sub_neg.mpr hk)] at h9
    have h10 : (m.ht (x t k) : ℝ) / R t + g / 2 ≤ (pane (z/2) (R t) : ℝ) / R t := by
      linarith [(abs_lt.mp (h6 k)).2]
    apply (div_le_div_iff_of_pos_right hr).mp
    rwa [add_div,mul_div_cancel_right₀ _ hr.ne']
  · intro d hd u hu
    obtain ⟨k,rfl,hk⟩ := hW d hd u hu
    have h9 := hg' k trivial
    rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hk))] at h9
    have h10 : (pane (z/2) (R t) : ℝ) / R t + g / 2 ≤ (m.ht (x t k) : ℝ) / R t := by
      linarith [(abs_lt.mp (h6 k)).1]
    apply (div_le_div_iff_of_pos_right hr).mp
    rwa [add_div,mul_div_cancel_right₀ _ hr.ne']

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
