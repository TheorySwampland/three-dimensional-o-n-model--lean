module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Chord

/-! A slightly smaller ball keeps both strict signs. A finite member of
the nested family then projects into the open ball with both signs intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {v : E} {b : ℝ} {f : E → ℝ} {g : E → ℝ}

theorem inner_ball_sign [Nontrivial E] (hf : Continuous f) (hg : Continuous g)
    (h1 : 0 < ∫ x in Metric.closedBall (0 : E) 1, f x)
    (h2 : 0 < ∫ x in Metric.closedBall (0 : E) 1, g x) :
    ∃ K ⊆ Metric.ball (0 : E) 1, ∃ δ : ℝ, 0 < δ ∧ Retains K f g δ := by
  obtain ⟨r,hm,hr,ht⟩ := exists_seq_strictMono_tendsto (1 : ℝ)
  let A := fun n => Metric.closedBall (0 : E) (r n)
  have he : (⋃ n, A n) =ᵐ[volume] Metric.closedBall (0 : E) 1 := by
    have h0 : (Metric.sphere (0 : E) 1)ᶜ ∈ ae volume := by
      rw [mem_ae_iff,compl_compl,Measure.addHaar_sphere]
    filter_upwards [h0] with x hx
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact Metric.closedBall_subset_closedBall (hr n).le hn
    · intro h
      have hd := lt_of_le_of_ne (Metric.mem_closedBall.mp h)
        (show dist x 0 ≠ 1 from hx)
      obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hd)).exists
      exact mem_iUnion.mpr ⟨n,Metric.mem_closedBall.mpr hn.le⟩
  have sign (u : E → ℝ) (hu : Continuous u)
      (h : 0 < ∫ x in Metric.closedBall (0 : E) 1, u x) :
      ∀ᶠ n in atTop, 0 < ∫ x in A n, u x := by
    have hi : IntegrableOn u (⋃ n, A n) := by
      refine (hu.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set ?_
      exact iUnion_subset fun n => Metric.closedBall_subset_closedBall (hr n).le
    have ht' := tendsto_setIntegral_of_monotone (fun _ => measurableSet_closedBall)
      (show Monotone A from fun _ _ h => Metric.closedBall_subset_closedBall (hm.monotone h)) hi
    rw [setIntegral_congr_set he] at ht'
    exact ht'.eventually (lt_mem_nhds h)
  obtain ⟨n,hn,hf',hg'⟩ := ((ht.eventually (lt_mem_nhds zero_lt_one)).and
    ((sign f hf h1).and (sign g hg h2))).exists
  have hp : 0 < volume.real (A n) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ hn).ne' measure_closedBall_lt_top.ne
  have hc : IsCompact (A n) := isCompact_closedBall _ _
  refine ⟨A n,Metric.closedBall_subset_ball (hr n),
    min ((∫ x in A n, f x) / volume.real (A n)) ((∫ x in A n, g x) / volume.real (A n)),
    lt_min (div_pos hf' hp) (div_pos hg' hp),⟨hc,convex_closedBall _ _,hp⟩,
    hf.continuousOn.integrableOn_compact hc,hg.continuousOn.integrableOn_compact hc,?_,?_⟩
  · exact (le_div_iff₀ hp).mp (min_le_left _ _)
  · exact (le_div_iff₀ hp).mp (min_le_right _ _)

theorem Body.project_sign {δ : ℝ} (hk : Body K) (hδ : 0 < δ) (hf : Continuous f)
    (c : Chord E) (hle : δ * volume.real K ≤ ∫ x in K, f x)
    (he : ∀ x ∈ K, f x - δ/2 < f (c.project x)) :
    0 < ∫ x in K, f (c.project x) := by
  have hi : IntegrableOn f K := hf.continuousOn.integrableOn_compact hk.compact
  have hj : IntegrableOn (fun _ => δ/2) K := integrableOn_const hk.compact.measure_lt_top.ne
  have hm := setIntegral_mono_on (hi.sub hj)
    ((hf.comp c.continuous_project).continuousOn.integrableOn_compact hk.compact)
    hk.compact.measurableSet (fun x hx => (he x hx).le)
  simp only [Pi.sub_apply,integral_sub hi hj,setIntegral_const,smul_eq_mul,
    Function.comp_apply] at hm
  linarith [mul_pos hδ hk.positive]

variable {ι : Type} [Fintype ι] [Nontrivial (EuclideanSpace ℝ ι)]

theorem project_stage {f g : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h1 : 0 < ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ ι) 1, f x)
    (h2 : 0 < ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ ι) 1, g x) :
    ∃ (c : Chord (EuclideanSpace ℝ ι)) (L : Set (EuclideanSpace ℝ ι)), Body L ∧
      (∀ x ∈ L, c.project x ∈ Metric.ball 0 1) ∧
      (0 < ∫ x in L, f (c.project x)) ∧ (0 < ∫ x in L, g (c.project x)) := by
  classical
  obtain ⟨K,hK,δ,hδ,h⟩ := inner_ball_sign hf hg h1 h2
  obtain ⟨r⟩ := scale_exists (EuclideanSpace ℝ ι)
  obtain ⟨A,h0,ha,hb,hn⟩ := h.sequence r axisPlane
  have hc := fun n => (hb n).body.compact
  have hp : Flat (⋂ n, A n) := fun p => narrow_constant ha hc (fun n => hn n p)
  have hs : (⋂ n, A n) ⊆ Metric.ball 0 1 := by
    rw [← h0] at hK
    exact (iInter_subset A 0).trans hK
  obtain ⟨c,hc'⟩ := hp.chord (nested_nonempty ha hc fun n => (hb n).body.nonempty) hs
  let U := (c.project ⁻¹' Metric.ball 0 1) ∩
    ({x | f x - δ/2 < f (c.project x)} ∩ {x | g x - δ/2 < g (c.project x)})
  have ho : IsOpen U := (Metric.isOpen_ball.preimage c.continuous_project).inter
    ((isOpen_lt (hf.sub continuous_const) (hf.comp c.continuous_project)).inter
      (isOpen_lt (hg.sub continuous_const) (hg.comp c.continuous_project)))
  have hu : (⋂ n, A n) ⊆ U := by
    intro x hx
    exact ⟨by simpa only [mem_preimage,hc' x hx] using hs hx,
      by simp [hc' x hx,half_pos hδ],by simp [hc' x hx,half_pos hδ]⟩
  obtain ⟨n,hsub⟩ := nested_eventually ha hc ho hu
  exact ⟨c,A n,(hb n).body,fun _ hx => (hsub hx).1,
    (hb n).body.project_sign hδ hf c (hb n).first_lower fun _ hx => (hsub hx).2.1,
    (hb n).body.project_sign hδ hg c (hb n).second_lower fun _ hx => (hsub hx).2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
