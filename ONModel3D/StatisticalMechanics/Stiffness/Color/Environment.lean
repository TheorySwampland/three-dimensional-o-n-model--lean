module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Empty
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The environment of a configuration as a configuration. Covering forgets the
signs of both colours, painting restores them, and the coordinates on the two
axes and the orthogonal component determine a spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory Function
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (Axes)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {E : Axes N} {σ η : SpinConfiguration N} {x y : Site} {ω ζ : Site → Bool}

theorem p_fold (E : Axes N) (v : Spin N) : ⟪E.p, (E.fold v).val⟫_ℝ = |⟪E.p, v.val⟫_ℝ| :=
  E.p_join _ _ _

theorem q_fold (E : Axes N) (v : Spin N) : ⟪E.q, (E.fold v).val⟫_ℝ = |⟪E.q, v.val⟫_ℝ| :=
  E.q_join _ _ _

theorem base_fold (E : Axes N) (v : Spin N) : E.base (E.fold v).val = E.base v.val :=
  E.base_join _ _ _

theorem p_tint (E : Axes N) (b c : Bool) (v : Spin N) :
    ⟪E.p, (tint E b c v).val⟫_ℝ = sign b * ⟪E.p, v.val⟫_ℝ := E.p_join _ _ _

theorem q_tint (E : Axes N) (b c : Bool) (v : Spin N) :
    ⟪E.q, (tint E b c v).val⟫_ℝ = sign c * ⟪E.q, v.val⟫_ℝ := E.q_join _ _ _

theorem base_tint (E : Axes N) (b c : Bool) (v : Spin N) :
    E.base (tint E b c v).val = E.base v.val := E.base_join _ _ _

theorem ext_config (h0 : ∀ x, E.base (σ x).val = E.base (η x).val)
    (h1 : ∀ x, coordinate E.p σ x = coordinate E.p η x)
    (h2 : ∀ x, coordinate E.q σ x = coordinate E.q η x) : σ = η :=
  funext fun x => E.ext_spin (h0 x) (h1 x) (h2 x)

theorem coordinate_p_cover (E : Axes N) (σ : SpinConfiguration N) :
    coordinate E.p (cover E σ) = amplitude E.p σ := funext fun x => p_fold E (σ x)

theorem coordinate_q_cover (E : Axes N) (σ : SpinConfiguration N) :
    coordinate E.q (cover E σ) = amplitude E.q σ := funext fun x => q_fold E (σ x)

theorem amplitude_p_cover (E : Axes N) (σ : SpinConfiguration N) :
    amplitude E.p (cover E σ) = amplitude E.p σ := by
  funext x
  change |coordinate E.p (cover E σ) x| = _
  rw [coordinate_p_cover, abs_of_nonneg (amplitude_nonneg _ _ _)]

theorem amplitude_q_cover (E : Axes N) (σ : SpinConfiguration N) :
    amplitude E.q (cover E σ) = amplitude E.q σ := by
  funext x
  change |coordinate E.q (cover E σ) x| = _
  rw [coordinate_q_cover, abs_of_nonneg (amplitude_nonneg _ _ _)]

theorem cover_mem (E : Axes N) (σ : SpinConfiguration N) : cover E σ ∈ covered E := fun x =>
  ⟨(abs_nonneg _).trans_eq (p_fold E (σ x)).symm, (abs_nonneg _).trans_eq (q_fold E (σ x)).symm⟩

theorem cover_of_mem (h : η ∈ covered E) : cover E η = η :=
  ext_config (fun _ => base_fold E _)
    (fun x => (p_fold E (η x)).trans (abs_of_nonneg (h x).1))
    (fun x => (q_fold E (η x)).trans (abs_of_nonneg (h x).2))

theorem cover_cover (E : Axes N) (σ : SpinConfiguration N) : cover E (cover E σ) = cover E σ :=
  cover_of_mem (cover_mem E σ)

theorem isClosed_covered (E : Axes N) : IsClosed (covered E) := by
  have h : covered E = ⋂ x, {η | 0 ≤ coordinate E.p η x} ∩ {η | 0 ≤ coordinate E.q η x} := by
    ext η
    simp [covered, coordinate]
  rw [h]
  exact isClosed_iInter fun x => (isClosed_le continuous_const (continuous_coordinate_at _ x)).inter
    (isClosed_le continuous_const (continuous_coordinate_at _ x))

/-- A continuous function on covered configurations is continuous after covering. -/
theorem continuous_comp_cover {G : SpinConfiguration N → ℝ} (h : ContinuousOn G (covered E)) :
    Continuous fun σ => G (cover E σ) :=
  h.comp_continuous (continuous_cover E) (cover_mem E)

theorem cover_paint (E : Axes N) (ω ζ : Site → Bool) (η : SpinConfiguration N) :
    cover E (paint E ω ζ η) = cover E η := by
  have hs (b : Bool) (t : ℝ) : |sign b * t| = |t| := by rw [abs_mul, Frozen.sign_abs, one_mul]
  refine ext_config (E := E) (fun x => ?_) (fun x => ?_) fun x => ?_
  · exact (base_fold E _).trans ((base_tint E _ _ _).trans (base_fold E _).symm)
  · refine (p_fold E _).trans (Eq.trans ?_ (p_fold E _).symm)
    exact (congrArg abs (p_tint E _ _ _)).trans (hs _ _)
  · refine (q_fold E _).trans (Eq.trans ?_ (q_fold E _).symm)
    exact (congrArg abs (q_tint E _ _ _)).trans (hs _ _)

theorem coordinate_p_paint (E : Axes N) (ω ζ : Site → Bool) (σ : SpinConfiguration N) :
    coordinate E.p (paint E ω ζ (cover E σ)) = tinted ω (amplitude E.p σ) :=
  funext fun _ => (p_tint E _ _ _).trans (congrArg _ (p_fold E _))

theorem coordinate_q_paint (E : Axes N) (ω ζ : Site → Bool) (σ : SpinConfiguration N) :
    coordinate E.q (paint E ω ζ (cover E σ)) = tinted ζ (amplitude E.q σ) :=
  funext fun _ => (q_tint E _ _ _).trans (congrArg _ (q_fold E _))

theorem base_paint (E : Axes N) (ω ζ : Site → Bool) (σ : SpinConfiguration N) (x : Site) :
    E.base (paint E ω ζ (cover E σ) x).val = E.base (σ x).val :=
  (base_tint E _ _ _).trans (base_fold E _)

theorem continuous_tint_joint (E : Axes N) (b c : Bool) : Continuous (tint E b c) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun x : Spin N => x.val := continuous_subtypeVal
  exact ((E.continuous_base.comp h1).add ((continuous_const.mul
    (continuous_const.inner (𝕜 := ℝ) h1)).smul continuous_const)).add
      ((continuous_const.mul (continuous_const.inner (𝕜 := ℝ) h1)).smul continuous_const)

theorem continuous_paint (E : Axes N) : Continuous
    fun p : (Site → Bool) × (Site → Bool) × SpinConfiguration N => paint E p.1 p.2.1 p.2.2 := by
  refine continuous_pi fun x => ?_
  have h : Continuous fun q : (Bool × Bool) × Spin N => tint E q.1.1 q.1.2 q.2 :=
    continuous_prod_of_discrete_left.mpr fun b => continuous_tint_joint E b.1 b.2
  exact h.comp (f := fun p : (Site → Bool) × (Site → Bool) × SpinConfiguration N =>
      ((p.1 x, p.2.1 x), p.2.2 x))
    ((((continuous_apply x).comp continuous_fst).prodMk
      ((continuous_apply x).comp (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_apply x).comp (continuous_snd.comp continuous_snd)))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
