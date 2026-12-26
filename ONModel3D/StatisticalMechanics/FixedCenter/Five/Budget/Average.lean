module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Rate
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Result

/-! Normalized averages of the three costs over the exterior law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget

open MeasureTheory Outer Split LeeYang PhaseDiagram

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] (P : Table N V E)

theorem integrable_outer {f : (V → Spin N) → ℝ}
    (hi : Integrable (fun η => P.w η * f η) (prior V N)) : Integrable f P.γ := by
  have hm := (P.w_cont.div_const P.Z).measurable.ennreal_ofReal
  rw [Table.γ, integrable_withDensity_iff_integrable_smul' hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (div_pos (P.w_pos _) P.Z_pos).le, div_mul_eq_mul_div]
  exact hi.div_const _

theorem integral_outer (f : (V → Spin N) → ℝ) :
    (∫ η, P.w η * f η ∂prior V N) = (∫ η, f η ∂P.γ) * P.Z := by
  rw [P.integral_γ, div_mul_cancel₀ _ P.Z_pos.ne']

theorem displacement_eq {d : V → ℝ} (hd : Box d) :
    P.displacement d = ∑ i, Moment.shift P.u P.v P.J P.s d i := by
  have hf := plus_weight P.u P.v P.ferro P.s d
  have hi (i : V) : Integrable (fun w => 2*w i - d i) (law d (P.positive d)) :=
    hf.integrable hd (by fun_prop)
  have he (w) : Path.gap d w = ∑ i, (2*w i - d i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply]
    ring
  simp only [Table.displacement, Moment.shift, avg, he]
  exact integral_finsetSum _ fun i _ => hi i

def drift := ∫ η, P.displacement (P.total η) ∂P.γ

theorem integral_shift :
    (∫ η, P.w η * ∑ i, Moment.shift P.u P.v P.J P.s (P.total η) i ∂prior V N) = drift P * P.Z := by
  rw [integral_outer]
  exact congrArg (· * P.Z) (integral_congr_ae (P.ae_box.mono fun _ hd => (displacement_eq P hd).symm))

variable [DecidableEq V] {D t l r : ℝ}

def retainedCost (l r : ℝ) :=
  ∫ η, retained P.u P.v P.J P.s (P.total η) l r ∂P.γ

def discardedCost (r : ℝ) :=
  ∫ η, discarded P.u P.v P.J P.s (P.total η) r ∂P.γ

def tailCost (K : ℕ) :=
  ∫ η, tail P.u P.v P.J P.s (P.total η) K ∂P.γ

variable {P} (h : Network P.u P.v P.J D)
include h

theorem int_retained (hN : 6 ≤ N.val) (hl : 1 ≤ l) (hl' : l < 2) (r : ℝ) :
    Integrable (fun η => retained P.u P.v P.J P.s (P.total η) l r) P.γ :=
  integrable_outer P (Moment.integrable_sum_above P.axes h P.s hN hl hl' r)

theorem int_discarded (hN : 6 ≤ N.val) (hr : 0 < r) :
    Integrable (fun η => discarded P.u P.v P.J P.s (P.total η) r) P.γ :=
  integrable_outer P (Moment.integrable_sum_below P.axes h P.s hN hr)

theorem int_tail (K : ℕ) : Integrable (fun η => tail P.u P.v P.J P.s (P.total η) K) P.γ :=
  integrable_outer P (Moment.integrable_sum_tail P.axes h P.s K)

theorem tail_le (ht : t ≤ 1/2) (hs : ∀ e, |P.s e| ≤ t) (K : ℕ) :
    tailCost P K ≤ (4*D*t^2 + Real.exp (Angular.price D 3)*Real.exp (-(K:ℝ))) * Fintype.card V := by
  refine (integral_mono_ae (int_tail h K) (integrable_const _) ?_).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  filter_upwards [P.ae_box] with η hd
  have hf := plus_weight P.u P.v P.ferro P.s (P.total η)
  have := hf.prob hd
  exact Angular.integral_tail_small h ht hs (μ := law (P.total η) (P.positive (P.total η)))
    (w := id) continuous_id.aestronglyMeasurable ((hf.ae_mem hd).mono fun _ hw =>
      ⟨hw.1, hw.2.trans hd.small⟩) K

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Budget
end
