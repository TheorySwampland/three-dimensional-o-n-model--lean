module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Mark.Gradient
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Mark.Mask
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Clip
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Pairing

/-! The observable on an interpolation slice and its pullback to the optimal
coupling. The field is evaluated in the chart, while the noise is added in
the original coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Mark

open MeasureTheory Transport Set
open Coordinate (Gradient encode)
open Amplify (G via)

variable {V : Type} [Fintype V] {b s H : ℝ} {c : ℝ → ℝ} {d : V → ℝ} {g : (V → ℝ) → V → ℝ}
    {μ ν : Measure (V → ℝ)} {p q : (V → ℝ) → ℝ} {π : Measure ((V → ℝ) × (V → ℝ))}

theorem measurable_velocity (hg : Gradient π c s H g) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hH : 0 ≤ H) : Measurable (Coordinate.field b d g ∘ encode b d) :=
  (hg.field_lipschitz hb hd hH).choose_spec.continuous.measurable.comp
    (Coordinate.measurable_encode b d)

theorem velocity_bound (hg : Gradient π c s H g) (hb : 0 < b) (hd : ∀ i, 0 < d i) :
    ∀ w i, |(Coordinate.field b d g ∘ encode b d) w i| ≤ H :=
  fun _ i => hg.field_bounded hb hd _ i

theorem ae_velocity_nonneg (hc : Heat.RegularCost c H) (hg : Gradient π c s H g)
    (hb : 0 < b) (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π)
    (ho : ∀ᵐ z ∂π, z.2 ≤ z.1) :
    ∀ᵐ w ∂π.map (point s), 0 ≤ (Coordinate.field b d g ∘ encode b d) w := by
  apply (ae_map_iff (continuous_point s).measurable.aemeasurable
    (measurableSet_le measurable_const (measurable_velocity hg hb hd hc.nonneg_bound))).mpr
  filter_upwards [hg.field_point_ae hb hp hq hs hπ, ho] with z hz hz'
  intro i
  rw [Function.comp_apply, hz]
  exact mul_nonneg (Coordinate.clip_nonneg hb (hd i).le _) ((hc.speed_mem hz').1 i)

variable {E : Type} [Fintype E] [DecidableEq V] {u v : E → V} {J : E → ℝ} {D : ℝ}

/-- The unobserved pairing on the slice is the retained price derivative on the plan. -/
theorem integral_via (hn : Network u v J D) (y : E → ℝ) (h : ℝ) (hc : Heat.RegularCost c H)
    (hg : Gradient π c s H g) (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hp : HasDensity (Icc 0 d) p μ) (hq : HasDensity (Icc 0 d) q ν)
    (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) :
    (∫ w, ∑ i, G u v J y b d (mask hc.toSmooth h s g w) w i *
      (Coordinate.field b d g ∘ encode b d) w i ∂π.map (point s)) =
      ∫ z, via u v J y b d h c s z ∂π := by
  have hB := measurable_mask hc.toSmooth h s hg.lipschitz.choose_spec.continuous.measurable
  have hF := measurable_G hn y hb d hB
  have hu := measurable_velocity hg hb hd hc.nonneg_bound
  have hm : Measurable (fun w => ∑ i, G u v J y b d (mask hc.toSmooth h s g w) w i *
      (Coordinate.field b d g ∘ encode b d) w i) := Finset.measurable_fun_sum Finset.univ fun i _ =>
    ((measurable_pi_apply i).comp hF).mul ((measurable_pi_apply i).comp hu)
  rw [integral_map (continuous_point s).measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_mask hc.toSmooth h hg.toExtendsSpeed, hg.field_point_ae hb hp hq hs hπ]
    with z hz he
  simp only [hz, via, Function.comp_apply, he]
  rfl

theorem pairing_nonneg (hn : Network u v J D) (y : E → ℝ) (h : ℝ) (hc : Heat.RegularCost c H)
    (hg : Gradient π c s H g) (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hp : HasDensity (Icc 0 d) p μ) (hq : HasDensity (Icc 0 d) q ν)
    (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) (ho : ∀ᵐ z ∂π, z.2 ≤ z.1) (σ : ℝ) :
    0 ≤ Replica.pairing (π.map (point s))
      (fun w => G u v J y b d (mask hc.toSmooth h s g w) w) (Coordinate.field b d g ∘ encode b d) σ :=
  Replica.pairing_nonneg (ae_G_nonneg hn y hb (hπ.ae_point_mem hp hq hs) _)
    (ae_velocity_nonneg hc hg hb hd hp hq hs hπ ho) σ

theorem via_nonneg (hn : Network u v J D) (y : E → ℝ) (h : ℝ) (hc : Heat.RegularCost c H)
    (hg : Gradient π c s H g) (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hp : HasDensity (Icc 0 d) p μ) (hq : HasDensity (Icc 0 d) q ν)
    (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) (ho : ∀ᵐ z ∂π, z.2 ≤ z.1) :
    0 ≤ ∫ z, via u v J y b d h c s z ∂π := by
  rw [← integral_via hn y h hc hg hb hd hp hq hs hπ]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_G_nonneg hn y hb (hπ.ae_point_mem hp hq hs) (mask hc.toSmooth h s g),
    ae_velocity_nonneg hc hg hb hd hp hq hs hπ ho] with w hF hv
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hF i) (hv i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Mark
end
