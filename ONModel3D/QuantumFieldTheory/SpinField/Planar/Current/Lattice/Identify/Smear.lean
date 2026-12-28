module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Riemann
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Positive

/-!
# The limit kernel of one bond, integrated over windows

The integral is continuous in the place of the bond away from the
windows, and it is the limit of the lattice readings at moving bonds.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Current.Lattice.Bound (IsLimit)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (mass)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {α : ℕ → Spacing} {G : Mixed} {i : Fin 3} {g : Block}
    {q : Point 2} {e : ℝ}

/-- Compact disjoint windows away from the place of the bond. -/
structure Clear (g : Block) (q : Point 2) : Prop where
  compact : g.compact
  separate : Pairwise fun i j => Disjoint (tsupport ⇑(g.f i)) (tsupport ⇑(g.f j))
  away : ∀ j, q ∉ tsupport ⇑(g.f j)

/-- The limit kernel at one bond and the points of the windows. -/
def fiber (G : Mixed) (i : Fin 3) (g : Block) (w : Point 2) (y : Config 2 g.n) : ℝ :=
  G (g.n + 1) (single_label i g.l) (Fin.cons w y)

/-- The limit kernel integrated over the windows. -/
def smear (G : Mixed) (i : Fin 3) (g : Block) (w : Point 2) : ℝ :=
  ∫ y : Config 2 g.n, mass g.f y * fiber G i g w y

theorem Clear.injective (h : Clear g q) {y : Config 2 g.n} (hy : ∀ j, y j ∈ tsupport ⇑(g.f j)) :
    Function.Injective (Fin.cons q y : Config 2 (g.n + 1)) := by
  refine Fin.cons_injective_iff.mpr ⟨fun ⟨j, hj⟩ => h.away j (hj ▸ hy j), fun j k hjk => ?_⟩
  by_contra hn
  exact Set.disjoint_left.mp (h.separate hn) (hy j) (hjk ▸ hy k)

theorem mass_inside {y : Config 2 g.n} (hy : mass g.f y ≠ 0) (j : Fin g.n) :
    y j ∈ tsupport ⇑(g.f j) :=
  subset_tsupport _ (Finset.prod_ne_zero_iff.mp hy j (Finset.mem_univ j))

theorem Clear.eventually (h : Clear g q) : ∀ᶠ w in 𝓝 q, Clear g w := by
  have ha : ∀ᶠ w in 𝓝 q, ∀ j, w ∉ tsupport ⇑(g.f j) := eventually_all.mpr fun j =>
    (isClosed_tsupport _).isOpen_compl.mem_nhds (h.away j)
  exact ha.mono fun w hw => ⟨h.compact, h.separate, hw⟩

theorem mass_continuous (g : Block) : Continuous (mass g.f) :=
  continuous_finsetProd _ fun j _ => (g.f j).continuous.comp (continuous_apply j)

theorem integrand_continuous (hG : IsLimit ν z α G) (h : Clear g q) (i : Fin 3) :
    Continuous fun y : Config 2 g.n => mass g.f y * fiber G i g q y := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : ∀ j, y j ∈ tsupport ⇑(g.f j)
  · have hc : Continuous fun y : Config 2 g.n => (Fin.cons q y : Config 2 (g.n + 1)) :=
      continuous_const.finCons (A := fun _ : Fin (g.n + 1) => Point 2) continuous_id
    exact (mass_continuous g).continuousAt.mul
      ((hG.analytic _ _ _ (h.injective hy)).continuousAt.comp
        (f := fun y : Config 2 g.n => (Fin.cons q y : Config 2 (g.n + 1))) hc.continuousAt)
  · obtain ⟨j, hj⟩ := not_forall.mp hy
    have hn : ∀ᶠ u : Config 2 g.n in 𝓝 y, u j ∉ tsupport ⇑(g.f j) :=
      (continuous_apply j).continuousAt.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hj)
    refine (continuousAt_const (y := (0 : ℝ))).congr (hn.mono fun u hu => ?_)
    have h₀ : mass g.f u = 0 := by
      by_contra hne
      exact hu (mass_inside hne j)
    change 0 = mass g.f u * _
    rw [h₀, zero_mul]

theorem integrand_integrable (hG : IsLimit ν z α G) (h : Clear g q) (i : Fin 3) :
    Integrable fun y : Config 2 g.n => mass g.f y * fiber G i g q y :=
  (integrand_continuous hG h i).integrable_of_hasCompactSupport
    ((mass_support h.compact).mono fun y hy h₀ => hy (by
      change mass g.f y * _ = 0
      rw [h₀, zero_mul]))

/-- The bonds near q and the points of the windows. -/
def tube (g : Block) (q : Point 2) (r : ℝ) : Set (Config 2 (g.n + 1)) :=
  {v | v 0 ∈ Metric.closedBall q r ∧ ∀ j : Fin g.n, v j.succ ∈ tsupport ⇑(g.f j)}

theorem tube_compact (hg : g.compact) (q : Point 2) (r : ℝ) : IsCompact (tube g q r) := by
  let B : Fin (g.n + 1) → Set (Point 2) :=
    Fin.cons (Metric.closedBall q r) fun j => tsupport ⇑(g.f j)
  have h : tube g q r = {v : Config 2 (g.n + 1) | ∀ j, v j ∈ B j} := by
    ext v
    simp [tube, B, Fin.forall_fin_succ]
  rw [h]
  refine isCompact_pi_infinite fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · exact isCompact_closedBall _ _
  · exact hg j

theorem Clear.exists_tube (h : Clear g q) : ∃ r : ℝ, 0 < r ∧
    (∀ w ∈ Metric.closedBall q r, Clear g w) ∧ ∀ v ∈ tube g q r, Function.Injective v := by
  obtain ⟨r, hr, hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h.eventually
  refine ⟨r, hr, fun w hw => hc hw, fun v hv => ?_⟩
  rw [← Fin.cons_self_tail v]
  exact (hc hv.1).injective hv.2

/-- The kernel varies uniformly little with the bond. -/
theorem fiber_near (hG : IsLimit ν z α G) (h : Clear g q) (i : Fin 3) (he : 0 < e) :
    ∀ᶠ w in 𝓝 q, ∀ y : Config 2 g.n, (∀ j, y j ∈ tsupport ⇑(g.f j)) →
      |fiber G i g w y - fiber G i g q y| ≤ e := by
  obtain ⟨r, hr, -, hi⟩ := h.exists_tube
  have hu := (tube_compact h.compact q r).uniformContinuousOn_of_continuous
    (f := G (g.n + 1) (single_label i g.l))
    fun v hv => (hG.analytic _ _ _ (hi v hv)).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu e he
  filter_upwards [Metric.closedBall_mem_nhds q hr, Metric.ball_mem_nhds q hδ] with w h₁ h₂ y hy
  refine (hd (Fin.cons w y) ⟨h₁, hy⟩ (Fin.cons q y) ⟨Metric.mem_closedBall_self hr.le, hy⟩ ?_).le
  refine (dist_pi_lt_iff hδ).mpr (Fin.cases h₂ fun j => ?_)
  simpa using hδ

theorem smear_continuousAt (hG : IsLimit ν z α G) (h : Clear g q) (i : Fin 3) :
    ContinuousAt (smear G i g) q := by
  let D := ∫ y, |mass g.f y|
  have hD : 0 ≤ D := integral_nonneg fun _ => abs_nonneg _
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  have he' : 0 < e / (D + 1) / 2 := by positivity
  filter_upwards [fiber_near hG h i he', h.eventually] with w hw hc
  have hm : Integrable fun y => |mass g.f y| :=
    ((mass_continuous g).integrable_of_hasCompactSupport (mass_support h.compact)).abs
  rw [Real.dist_eq, smear, smear, ← integral_sub (integrand_integrable hG hc i)
    (integrand_integrable hG h i)]
  have hb := norm_integral_le_of_norm_le (hm.mul_const (e / (D + 1) / 2)) (f := fun y =>
    mass g.f y * fiber G i g w y - mass g.f y * fiber G i g q y) (.of_forall fun y => by
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      by_cases hy : mass g.f y = 0
      · simp [hy]
      · exact mul_le_mul_of_nonneg_left (hw y (mass_inside hy)) (abs_nonneg _))
  rw [integral_mul_const, Real.norm_eq_abs] at hb
  refine hb.trans_lt ?_
  have h₁ : D * (e / (D + 1) / 2) ≤ e / 2 := by
    rw [show D * (e / (D + 1) / 2) = D / (D + 1) * (e / 2) by ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  exact h₁.trans_lt (half_lt_self he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
