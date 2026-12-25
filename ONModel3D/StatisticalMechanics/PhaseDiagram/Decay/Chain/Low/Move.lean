module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Mirror

/-! Ordinary sites approaching a prescribed point. In the Newton units a difference of two
such sites has reflected square tending to zero. The slab estimate then moves a label by
any displacement of order `o(R)` in a word with separated shadows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open Tensor (point point_apply point_sub corner)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ι : Type} {l : Filter ι} {R : ι → ℕ} {x y : ι → Site} {p q : Space} {a b : Fin 3} {m : ℝ}

theorem point_corner_limit (hR : Tendsto R l atTop) (p : Space) :
    Tendsto (fun t => point (R t) (corner (R t) p)) l (𝓝 p) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hR)))
  filter_upwards [hR.eventually (eventually_ge_atTop 1)] with t ht using Tensor.norm_corner_le ht p

theorem pane_limit (hR : Tendsto R l atTop) (m : ℝ) :
    Tendsto (fun t => (pane m (R t) : ℝ) / R t) l (𝓝 (2 * m)) := by
  have h1 : Tendsto (fun t => (1:ℝ) / R t) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hR)
  have h2 := tendsto_const_nhds (x := 2 * m) (f := l)
  have h3 := h2.sub h1
  rw [sub_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h2 ?_ ?_
  · filter_upwards [hR.eventually (eventually_ge_atTop 1)] with t ht
    have ht' : (0 : ℝ) < R t := by exact_mod_cast ht
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ ht']
    exact (Int.lt_floor_add_one _).le
  · filter_upwards [hR.eventually (eventually_ge_atTop 1)] with t ht
    have ht' : (0 : ℝ) < R t := by exact_mod_cast ht
    rw [div_le_iff₀ ht']
    exact Int.floor_le _

theorem mirror_limit (hR : Tendsto R l atTop) (hx : Tendsto (fun t => point (R t) (x t)) l (𝓝 p))
    (a : Fin 3) (m : ℝ) : Tendsto (fun t => point (R t) ((Normal.axis a).mirror (pane m (R t)) (x t)))
      l (𝓝 (image a m p)) := by
  have h1 : Tendsto (fun t => (point (R t) ((Normal.axis a).mirror (pane m (R t)) (x t))).ofLp)
      l (𝓝 (image a m p).ofLp) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    have hk : Tendsto (fun t => point (R t) (x t) k) l (𝓝 (p k)) :=
      ((EuclideanSpace.proj k).continuous.tendsto _).comp hx
    by_cases ha : k = a
    · subst k
      rw [image_self]
      refine ((pane_limit hR m).sub hk).congr fun t => ?_
      rw [point_apply,point_apply,Normal.axis_mirror]
      simp [QFTInfra.LatticeMaximalCorrelation.axisReflection,sub_div]
    · have he : image a m p k = p k := by simp [image,slide,ha]
      rw [he]
      refine hk.congr fun t => ?_
      rw [point_apply,point_apply,Normal.axis_mirror]
      simp [QFTInfra.LatticeMaximalCorrelation.axisReflection,ha]
  exact ((PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.continuous.tendsto _).comp h1

theorem site_pair_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hR : Tendsto R l atTop) (hx : Tendsto (fun t => point (R t) (x t)) l (𝓝 p))
    (hy : Tendsto (fun t => point (R t) (y t)) l (𝓝 q)) (hne : q ≠ p) (s : Bool) :
    Tendsto (fun t => mean i j ν (R t) [.site s (x t),.site (!s) (y t)]) l (𝓝 ‖q - p‖⁻¹) := by
  have hd : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have ht : Tendsto (fun t => ‖point (R t) (y t - x t)‖) l (𝓝 ‖q - p‖) := by
    simp only [point_sub]
    exact (hy.sub hx).norm
  have he : Tendsto (fun t => charge i j 1 ν (y t - x t) / axial i j ν (R t) -
      ‖point (R t) (y t - x t)‖⁻¹) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    filter_upwards [hR.eventually (hf.newton _ (‖q - p‖ + 1) _ (half_pos hd) (half_pos hη)),
      ht.eventually_const_lt (half_lt_self hd),ht.eventually_lt_const (lt_add_one _)] with t h1 h2 h3
    rw [Real.dist_eq,sub_zero]
    exact (h1 _ h2.le h3.le).trans_lt (half_lt_self hη)
  simpa only [mean_site h hij,sub_add_cancel,zero_add] using he.add (ht.inv₀ hd.ne')

/-- The two sites in a difference. -/
def jump (s : Bool) (x y : Site) : List (ℝ × List Atom) :=
  [(1,[.site s x]),(-1,[.site s y])]

theorem jump_echo (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hR : Tendsto R l atTop) (hx : Tendsto (fun t => point (R t) (x t)) l (𝓝 p))
    (hy : Tendsto (fun t => point (R t) (y t)) l (𝓝 p)) (hp : p b < m) (s : Bool) :
    Tendsto (fun t => echo ν (.axis b) (pane m (R t))
      (combination i j ν (R t) (jump s (x t) (y t)))) l (𝓝 0) := by
  have hn : image b m p ≠ p := by
    intro he
    have := congrArg (fun z : Space => z b) he
    rw [image_self] at this
    linarith
  have h1 := mirror_limit hR hx b m
  have h2 := mirror_limit hR hy b m
  have h3 := ((site_pair_limit h hij hf hR hx h1 hn s).sub
    (site_pair_limit h hij hf hR hx h2 hn s)).sub ((site_pair_limit h hij hf hR hy h1 hn s).sub
      (site_pair_limit h hij hf hR hy h2 hn s))
  simp only [sub_self] at h3
  refine h3.congr fun t => ?_
  rw [echo_combination]
  simp only [jump,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,mirrored,Atom.push,
    Atom.flip,Atom.site,Finsupp.mapDomain_single,List.cons_append,List.nil_append]
  ring

/-- A single label can move between any two sequences approaching the same point. -/
theorem jump_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hR : Tendsto R l atTop) (hx : Tendsto (fun t => point (R t) (x t)) l (𝓝 p))
    (hy : Tendsto (fun t => point (R t) (y t)) l (𝓝 p)) (s : Bool)
    {W : ι → List Atom} {κ Λ : ℝ} {n : ℕ} (hκ : 0 < κ)
    (hW : ∀ᶠ t in l, (W t).length ≤ n ∧ Spread κ Λ 1 (R t) (W t) ∧
      ∀ d ∈ W t, ∀ z ∈ d.region, 2 * κ * R t ≤ |(z a : ℝ) - p a * R t|) :
    Tendsto (fun t => mean i j ν (R t) (.site s (x t) :: W t) -
      mean i j ν (R t) (.site s (y t) :: W t)) l (𝓝 0) := by
  obtain ⟨b,hba⟩ : ∃ b : Fin 3, b ≠ a := exists_ne a
  let m := p b + κ
  let L := max (max Λ (‖p‖ + κ)) (max |p a| (|m| + 1))
  have hw := slab_word (hf.bounded h hij) (hf.slab h hij)
  have he := jump_echo h hij hf hR hx hy (show p b < m from lt_add_of_pos_right _ hκ) s
  have hL : |m| + 1 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hpL : ‖p‖ + κ ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have ht : |2 * m| < 2 * L := by rw [abs_mul,abs_two]; linarith
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨ζ,R₀,hζ,h1⟩ := hw (n + 2) κ κ L 1 (η / 2) hκ le_rfl (half_pos hη)
  filter_upwards [hW,he.eventually_lt_const hζ,hR.eventually (eventually_ge_atTop R₀),
    hR.eventually (eventually_ge_atTop 1),((pane_limit hR m).abs).eventually_lt_const ht,
    (tendsto_iff_norm_sub_tendsto_zero.mp hx).eventually_lt_const hκ,
    (tendsto_iff_norm_sub_tendsto_zero.mp hy).eventually_lt_const hκ]
    with t ⟨hlen,hS,hd⟩ hz hR₀ hR1 h2 h3 h4
  have hr : (0:ℝ) < R t := by exact_mod_cast hR1
  rw [abs_div,Nat.abs_cast,div_lt_iff₀ hr] at h2
  let T := jump s (x t) (y t)
  have h5 (u : ℝ × List Atom) (hu : u ∈ T) : |u.1| = 1 ∧
      ∃ w, u.2 = [.site s w] ∧ ‖point (R t) w - p‖ ≤ κ := by
    simp only [T,jump,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨abs_one,_,rfl,h3.le⟩
    · exact ⟨by simp,_,rfl,h4.le⟩
  have h6 := h1 (R t) hR₀ T (W t) a b (p a) (pane m (R t)) hba.symm
    (by simp [T,jump]) (fun u hu => ?_) ((le_max_left _ _).trans (le_max_right _ _))
    (by omega) (hS.mono le_rfl ((le_max_left _ _).trans (le_max_left _ _))) hd h2.le
    (.inl fun u hu d hd z hz => ?_) hz.le
  · rw [combination_mean i j ν (R t) _ (continuous_value i j ν (R t) _)] at h6
    simp only [T,jump,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,← value_append,
      one_mul,neg_mul,add_zero,List.cons_append,List.nil_append,← sub_eq_add_neg] at h6
    rw [Real.dist_eq,sub_zero]
    exact h6.trans_lt (half_lt_self hη)
  · obtain ⟨hu1,w,hw,hw'⟩ := h5 u hu
    rw [hw]
    refine ⟨hu1.le,by simp,⟨fun d hd => ?_,by simp⟩,fun d hd z hz => ?_⟩
    · rw [List.mem_singleton.mp hd]
      refine ⟨by simp [Atom.site,Atom.weight],fun z hz => ?_⟩
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hz)]
      exact site_norm hR1 (by linarith [norm_le_norm_sub_add (point (R t) w) p])
    · rw [List.mem_singleton.mp hd] at hz
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hz)]
      exact site_coord hR1 hw' a
  · obtain ⟨-,w,hw,hw'⟩ := h5 u hu
    rw [hw] at hd
    rw [List.mem_singleton.mp hd] at hz
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hz)]
    refine Int.le_floor.mpr ?_
    push_cast
    simp only [m]
    linarith [(abs_le.mp (site_coord hR1 hw' b)).2]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
