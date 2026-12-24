module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Swing
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Transport

/-! The reference measure of a finite graph in two orthogonal axes. A
configuration is given by the orthogonal components, independent uniform angles
in the first quadrant and independent fair signs on both axes,
continuity/scalar-variance/transport.md, the first display. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory Set
open LeeYang (prior)
open FixedCenter.Large.Wick (signed)
open scoped InnerProductSpace

variable {V : Type*} {N : ℕ+}

/-- An identity between two images of a product law holds at all sites. -/
theorem integral_pi_of_map_eq {W X Y Z : Type*} [Fintype W] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : X → Z} {φ : X → Y → Z} (hA : Measurable A)
    (hφ : Measurable fun x : X × Y => φ x.1 x.2)
    (h : μ.map A = (μ.prod ν).map fun x : X × Y => φ x.1 x.2) {G : (W → Z) → ℝ}
    (hG : StronglyMeasurable G) {C : ℝ} (hC : ∀ z, ‖G z‖ ≤ C) :
    ∫ u, G (fun i => A (u i)) ∂(Measure.pi fun _ : W => μ) =
      ∫ u, ∫ t, G (fun i => φ (u i) (t i)) ∂(Measure.pi fun _ : W => ν)
        ∂(Measure.pi fun _ : W => μ) := by
  have hp : IsProbabilityMeasure (μ.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have h1 : MeasurePreserving (fun u : W → X => fun i => A (u i)) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ.map A) :=
    measurePreserving_pi (fun _ => μ) (fun _ => μ.map A) (f := fun _ => A) fun _ => ⟨hA, rfl⟩
  have h2 : MeasurePreserving (fun x : W → X × Y => fun i => φ (x i).1 (x i).2)
      (Measure.pi fun _ => μ.prod ν) (Measure.pi fun _ => μ.map A) :=
    measurePreserving_pi (fun _ => μ.prod ν) (fun _ => μ.map A)
      (f := fun _ x => φ x.1 x.2) fun _ => ⟨hφ, h.symm⟩
  have h3 := measurePreserving_arrowProdEquivProdArrow X Y W (fun _ => μ) fun _ => ν
  have e1 := integral_map (μ := Measure.pi fun _ : W => μ) h1.measurable.aemeasurable
    (f := G) hG.aestronglyMeasurable
  have e2 := integral_map (μ := Measure.pi fun _ : W => μ.prod ν)
    h2.measurable.aemeasurable (f := G) hG.aestronglyMeasurable
  rw [h1.map_eq] at e1
  rw [h2.map_eq] at e2
  have hm : Measurable fun x : (W → X) × (W → Y) => fun i => φ (x.1 i) (x.2 i) := by
    refine measurable_pi_iff.mpr fun i => ?_
    have hj : Measurable fun x : (W → X) × (W → Y) => (x.1 i, x.2 i) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact hφ.comp hj
  have hi : Integrable (fun x : (W → X) × (W → Y) => G fun i => φ (x.1 i) (x.2 i))
      ((Measure.pi fun _ : W => μ).prod (Measure.pi fun _ : W => ν)) :=
    Integrable.of_bound (hG.comp_measurable hm).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC _)
  rw [← e1, e2, ← integral_prod _ hi]
  exact h3.integral_comp' (g := fun x : (W → X) × (W → Y) => G fun i => φ (x.1 i) (x.2 i))

namespace Axes

variable (E : Axes N)

/-- Spins are equal if their components in the plane and outside it agree. -/
theorem ext_spin {u w : Spin N} (h0 : E.base u.val = E.base w.val)
    (h1 : ⟪E.p, u.val⟫_ℝ = ⟪E.p, w.val⟫_ℝ) (h2 : ⟪E.q, u.val⟫_ℝ = ⟪E.q, w.val⟫_ℝ) : u = w := by
  refine Subtype.ext ?_
  rw [← E.join_self u.val, ← E.join_self w.val, join, join, h0, h1, h2]

/-- The same axes in the opposite order. -/
def swap : Axes N := ⟨E.q, E.p, E.norm_q, E.norm_p, E.inner_qp⟩

theorem swap_base (v : SpinSpace N) : E.swap.base v = E.base v := by
  change v - ⟪E.q, v⟫_ℝ • E.q - ⟪E.p, v⟫_ℝ • E.p = _
  rw [base]
  abel

theorem p_mirror (s : V → ℤˣ) (σ : V → Spin N) (i : V) :
    ⟪E.p, (mirror E.p s σ i).val⟫_ℝ = ((s i : ℤ) : ℝ) * ⟪E.p, (σ i).val⟫_ℝ :=
  congrFun (along_mirror E.norm_p s σ) i

theorem q_mirror (s : V → ℤˣ) (σ : V → Spin N) (i : V) :
    ⟪E.q, (mirror E.p s σ i).val⟫_ℝ = ⟪E.q, (σ i).val⟫_ℝ := by
  simp only [mirror_val E.norm_p, inner_add_right, inner_sub_right, real_inner_smul_right,
    E.inner_qp]
  ring

theorem base_mirror (s : V → ℤˣ) (σ : V → Spin N) (i : V) :
    E.base (mirror E.p s σ i).val = E.base (σ i).val := by
  rw [base, p_mirror, q_mirror, mirror_val E.norm_p, base]
  abel

/-- The configuration with angles `t`. -/
def points (u : V → Spin N) (t : V → ℝ) (i : V) : Spin N := E.point (u i) (t i)

/-- The configuration with orthogonal components read from `u`, angles `t` and
signs `s` and `z` on the two axes. -/
def sample (u : V → Spin N) (t : V → ℝ) (s z : V → ℤˣ) : V → Spin N :=
  mirror E.p s (mirror E.q z (E.points u t))

/-- The lengths of the projections to the plane. -/
def radii (u : V → Spin N) (i : V) : ℝ := E.radius (u i).val

theorem along_p_sample (u : V → Spin N) (t : V → ℝ) (s z : V → ℤˣ) :
    along E.p (vectors (E.sample u t s z)) = signed s (first (E.radii u) t) := by
  funext i
  refine (E.p_mirror s _ i).trans (congrArg _ ?_)
  refine (E.swap.q_mirror z _ i).trans ?_
  exact E.p_join _ _ _

theorem along_q_sample (u : V → Spin N) (t : V → ℝ) (s z : V → ℤˣ) :
    along E.q (vectors (E.sample u t s z)) = signed z (second (E.radii u) t) := by
  funext i
  refine (E.q_mirror s _ i).trans ((E.swap.p_mirror z _ i).trans (congrArg _ ?_))
  exact E.q_join _ _ _

theorem base_sample (u : V → Spin N) (t : V → ℝ) (s z : V → ℤˣ) (i : V) :
    E.base (E.sample u t s z i).val = E.base (u i).val := by
  rw [sample, base_mirror, ← swap_base]
  refine (E.swap.base_mirror z _ i).trans ((E.swap_base _).trans ?_)
  exact E.base_join _ _ _

theorem continuous_points : Continuous fun x : (V → Spin N) × (V → ℝ) => E.points x.1 x.2 :=
  continuous_pi fun i => E.continuous_point_of
    ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)

theorem continuous_mirror (p : SpinSpace N) (s : V → ℤˣ) : Continuous (mirror (N := N) p s) :=
  continuous_pi fun i => (PhaseDiagram.rotateSpin _).continuous.comp (continuous_apply i)

theorem continuous_sample (s z : V → ℤˣ) :
    Continuous fun x : (V → Spin N) × (V → ℝ) => E.sample x.1 x.2 s z :=
  (continuous_mirror _ s).comp ((continuous_mirror _ z).comp E.continuous_points)

variable [Fintype V]

/-- Fold the signs on both axes at every site. -/
theorem integral_fold_sites {G : (V → Spin N) → ℝ} (hG : Continuous G) :
    ∫ u, G (fun i => E.fold (u i)) ∂prior V N =
      ∫ u, ∫ t, G (E.points u t) ∂angles V ∂prior V N := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  exact integral_pi_of_map_eq E.continuous_fold.measurable E.continuous_point.measurable E.map_fold
    hG.stronglyMeasurable fun z => hC z trivial

variable [DecidableEq V]

/-- The average over the signs on both axes. -/
def signAverage (F : (V → ℤˣ) → (V → ℤˣ) → ℝ) : ℝ :=
  (∑ s, ∑ z, F s z) / (2 ^ Fintype.card V * 2 ^ Fintype.card V)

omit [Fintype V] [DecidableEq V] in
theorem mirror_fold (u : V → Spin N) : ∃ a b : V → ℤˣ,
    (fun i => E.fold (u i)) = mirror E.p a (mirror E.q b u) := by
  classical
  let c (v : SpinSpace N) (i : V) : ℤˣ := if 0 ≤ ⟪v, (u i).val⟫_ℝ then 1 else -1
  have hc (v : SpinSpace N) (i : V) :
      ((c v i : ℤ) : ℝ) * ⟪v, (u i).val⟫_ℝ = |⟪v, (u i).val⟫_ℝ| := by
    by_cases h : 0 ≤ ⟪v, (u i).val⟫_ℝ
    · simp [c, h, abs_of_nonneg h]
    · simp [c, h, abs_of_neg (not_le.mp h)]
  refine ⟨c E.p, c E.q, funext fun i => E.ext_spin ?_ ?_ ?_⟩
  · rw [base_mirror, ← swap_base E (mirror E.q _ _ _).val]
    refine Eq.trans ?_ (E.swap.base_mirror _ _ i).symm
    rw [swap_base]
    exact E.base_join _ _ _
  · rw [p_mirror]
    refine (E.p_join _ _ _).trans ?_
    rw [← hc]
    exact congrArg _ (E.swap.q_mirror _ _ i).symm
  · rw [q_mirror]
    refine (E.q_join _ _ _).trans ?_
    rw [← hc]
    exact (E.swap.p_mirror _ _ i).symm

omit [Fintype V] [DecidableEq V] in
theorem mirror_mirror (s z a b : V → ℤˣ) (σ : V → Spin N) :
    mirror E.p s (mirror E.q z (mirror E.p a (mirror E.q b σ))) =
      mirror E.p (s * a) (mirror E.q (z * b) σ) := by
  have hp (s : V → ℤˣ) (σ : V → Spin N) (i : V) := E.p_mirror s σ i
  have hq (s : V → ℤˣ) (σ : V → Spin N) (i : V) := E.q_mirror s σ i
  have hp' (s : V → ℤˣ) (σ : V → Spin N) (i : V) :
      ⟪E.q, (mirror E.q s σ i).val⟫_ℝ = ((s i : ℤ) : ℝ) * ⟪E.q, (σ i).val⟫_ℝ := E.swap.p_mirror s σ i
  have hq' (s : V → ℤˣ) (σ : V → Spin N) (i : V) :
      ⟪E.p, (mirror E.q s σ i).val⟫_ℝ = ⟪E.p, (σ i).val⟫_ℝ := E.swap.q_mirror s σ i
  have h0 (s : V → ℤˣ) (σ : V → Spin N) (i : V) :
      E.base (mirror E.q s σ i).val = E.base (σ i).val := by
    rw [← swap_base, ← swap_base E (σ i).val]
    exact E.swap.base_mirror s σ i
  refine funext fun i => E.ext_spin ?_ ?_ ?_
  · simp only [base_mirror, h0]
  · simp only [hp, hq', Pi.mul_apply, Units.val_mul, Int.cast_mul, mul_assoc]
  · simp only [hq, hp', Pi.mul_apply, Units.val_mul, Int.cast_mul, mul_assoc]

/-- The reference measure in the coordinates of the two axes. -/
theorem integral_sample {G : (V → Spin N) → ℝ} (hG : Continuous G) :
    ∫ σ, G σ ∂prior V N =
      ∫ u, ∫ t, signAverage (fun s z => G (E.sample u t s z)) ∂angles V ∂prior V N := by
  let A (σ : V → Spin N) : ℝ := signAverage fun s z => G (mirror E.p s (mirror E.q z σ))
  have hs (s z : V → ℤˣ) : Continuous fun σ => G (mirror E.p s (mirror E.q z σ)) :=
    hG.comp ((continuous_mirror _ s).comp (continuous_mirror _ z))
  have cA : Continuous A := (continuous_finsetSum _ fun s _ =>
    continuous_finsetSum _ fun z _ => hs s z).div_const _
  have hc : (Fintype.card (V → ℤˣ) : ℝ) = 2 ^ Fintype.card V := by
    have hu : Fintype.card ℤˣ = 2 := by decide
    rw [Fintype.card_fun, hu]
    push_cast
    rfl
  have h1 : ∫ σ, A σ ∂prior V N = ∫ σ, G σ ∂prior V N := by
    have hi (s z : V → ℤˣ) : ∫ σ, G (mirror E.p s (mirror E.q z σ)) ∂prior V N =
        ∫ σ, G σ ∂prior V N :=
      (integral_mirror E.q z fun σ => G (mirror E.p s σ)).trans (integral_mirror E.p s G)
    simp only [A, signAverage]
    rw [integral_div, integral_finsetSum _ fun s _ =>
      integrable_finsetSum _ fun z _ => integrable_prior (hs s z)]
    have hi2 (s : V → ℤˣ) : ∫ σ, ∑ z, G (mirror E.p s (mirror E.q z σ)) ∂prior V N =
        2 ^ Fintype.card V * ∫ σ, G σ ∂prior V N := by
      rw [integral_finsetSum _ fun z _ => integrable_prior (hs s z)]
      simp only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    simp only [hi2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    field_simp
  have h2 (u : V → Spin N) : A (fun i => E.fold (u i)) = A u := by
    obtain ⟨a, b, hab⟩ := E.mirror_fold u
    simp only [A, signAverage, hab, mirror_mirror]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun s => ?_
    exact Fintype.sum_equiv (Equiv.mulRight b) _ _ fun z => rfl
  rw [← h1]
  refine Eq.trans ?_ (E.integral_fold_sites cA)
  simp only [h2]

end Axes

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
