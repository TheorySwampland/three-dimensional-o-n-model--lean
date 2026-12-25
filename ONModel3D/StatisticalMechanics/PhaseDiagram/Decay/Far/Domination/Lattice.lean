module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Predict
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Statement
import Mathlib.Tactic

/-! The bound of the finite graphs read on the lattice, arrival/project.md (4). The readings
of the frames are bilinear readings along two orthogonal axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination

open Filter Function MeasureTheory Stiffness Stiffness.Predict LayerBridge.Capacity
open LeeYang (mean)
open Markov (spins vectors)
open Duration (Window window push)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {r : ℕ} {w w' : Window}
  {i j k : Fin N} {c : Site → Site → ℝ} {g : SpinConfiguration N → ℝ}

/-- The unit vector of a component. -/
def pole (k : Fin N) : SpinSpace N := EuclideanSpace.single k 1

theorem axis_frame (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : IsFrame (pole i) (pole j) (pole k) := by
  constructor <;> simp [pole, EuclideanSpace.inner_single_left, hij, hik, hjk]

theorem inner_axis (k : Fin N) (v : SpinSpace N) : ⟪pole k, v⟫_ℝ = v k := by
  simp [pole, EuclideanSpace.inner_single_left]

theorem window_eq (w : Window) (σ : SpinConfiguration N) :
    window i j w σ = (signal w (pole i) σ : ℂ) + Complex.I * (signal w (pole j) σ : ℂ) := by
  simp only [window, signal, Finsupp.sum, inner_axis, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, QuantumFieldTheory.SpinField.Critical.Charge.coord]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

theorem far_eq (σ : SpinConfiguration N) : far i j w w' σ =
    signal w (pole i) σ * signal w' (pole i) σ - signal w (pole j) σ * signal w' (pole j) σ := by
  rw [far, window_eq, window_eq]
  simp [Complex.mul_re, Complex.add_re, Complex.add_im]

theorem predict_eq (w : Window) (k : Fin N) : predict ν r w k =
    ν.toMeasure[signal w (pole k) | MeasurableSpace.comap (look r) inferInstance] := by
  have h : signal w (pole k) = fun σ => w.sum fun x a => a * (σ x).val k := by
    funext σ
    simp only [signal, inner_axis]
  rw [predict, h]

theorem quad_diff (B : Finset Site) (c : Site → Site → ℝ) (u v : SpinSpace N)
    (σ : SpinConfiguration N) : quad B c u u σ - quad B c v v σ = diff B c u v (vectors σ) := by
  simp only [quad, diff, ← Finset.sum_sub_distrib, vectors, mul_sub]

theorem quad_half (B : Finset Site) (hc : ∀ x y, c x y = c y x) (u v : SpinSpace N)
    (σ : SpinConfiguration N) :
    diff B c u v (vectors σ) = 2 * quad B c (half u v) (half u (-v)) σ := by
  have h1 : ∑ x ∈ B, ∑ y ∈ B, c x y * (⟪u, (σ x).val⟫_ℝ * ⟪v, (σ y).val⟫_ℝ) =
      ∑ x ∈ B, ∑ y ∈ B, c x y * (⟪v, (σ x).val⟫_ℝ * ⟪u, (σ y).val⟫_ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hc y x]; ring
  have h2 : 2 * quad B c (half u v) (half u (-v)) σ = diff B c u v (vectors σ) +
      (∑ x ∈ B, ∑ y ∈ B, c x y * (⟪v, (σ x).val⟫_ℝ * ⟪u, (σ y).val⟫_ℝ) -
        ∑ x ∈ B, ∑ y ∈ B, c x y * (⟪u, (σ x).val⟫_ℝ * ⟪v, (σ y).val⟫_ℝ)) := by
    simp only [quad, diff, vectors, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [half, real_inner_smul_left, inner_add_left, inner_neg_left]
    linear_combination (2 * c x y * (⟪u, (σ x).val⟫_ℝ + ⟪v, (σ x).val⟫_ℝ) *
      (⟪u, (σ y).val⟫_ℝ - ⟪v, (σ y).val⟫_ℝ)) * two_inv_sq
  rw [h2, h1, sub_self, add_zero]

/-- The readings of the box from its spins. -/
def scene (r : ℕ) (c : Site → Site → ℝ) (i j k : Fin N) (ζ : {x // x ∈ box r} → Spin N) : ℝ :=
  sight (box r) c (pole i) (pole j) (pole k) (fill r ζ)

theorem view_fill (c : Site → Site → ℝ) (u v : SpinSpace N) (σ : SpinConfiguration N) :
    view (box r) c u v (fill r (look r σ)) = view (box r) c u v σ :=
  view_dependsOn fun _ hx => fill_look σ (Finset.mem_coe.mp hx)

theorem scene_look (σ : SpinConfiguration N) :
    scene r c i j k (look r σ) = sight (box r) c (pole i) (pole j) (pole k) σ := by
  simp only [scene, sight, view_fill]

theorem continuous_lattice (B : Finset Site) (c : Site → Site → ℝ) (u v : SpinSpace N) :
    Continuous (view (N := N) B c u v) := by
  have h (u : SpinSpace N) (x : Site) : Continuous fun σ : SpinConfiguration N => ⟪u, (σ x).val⟫_ℝ :=
    continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x))
  exact continuous_small.comp (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul (((h u x).mul (h u y)).sub ((h v x).mul (h v y))))

theorem continuous_scene : Continuous (scene (N := N) r c i j k) := by
  have h (u v : SpinSpace N) := (continuous_lattice (box r) c u v).comp (continuous_fill r)
  exact ((((h _ _).add (h _ _)).add (h _ _)).add (h _ _)).add (h _ _)

/-- The bound on a torus. -/
theorem torus_le {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {p : Site →+ T} (hβ : 0 ≤ β)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : Set.InjOn p ((box r ∪ (w.support ∪ w'.support) : Finset Site) : Set Site))
    (hg : Continuous g) (hgr : ∀ σ τ, Set.EqOn σ τ (box r : Set Site) → g σ = g τ)
    (hw : 0 ≤ w) (hw' : 0 ≤ w') (hwr : ∀ x ∈ w.support, x ∉ box r) (hwr' : ∀ x ∈ w'.support, x ∉ box r)
    (hle : ∀ σ, |g σ| ≤ 2 * view (box r) c (pole i) (pole j) σ) :
    |∫ σ, g σ * far i j w w' σ ∂(torusState N β p).toMeasure| ≤
      24 * (∫ σ, scene r c i j k (look r σ) * torusGuess β p r w (pole i) (look r σ) ^ 2
          ∂(torusState N β p).toMeasure +
        ∫ σ, scene r c i j k (look r σ) * torusGuess β p r w (pole j) (look r σ) ^ 2
          ∂(torusState N β p).toMeasure +
        ∫ σ, scene r c i j k (look r σ) * torusGuess β p r w' (pole i) (look r σ) ^ 2
          ∂(torusState N β p).toMeasure +
        ∫ σ, scene r c i j k (look r σ) * torusGuess β p r w' (pole j) (look r σ) ^ 2
          ∂(torusState N β p).toMeasure) := by
  let S := (box r).image p
  let d (s t : T) : ℝ := c (back p r s) (back p r t)
  have hb : Set.InjOn p (box r : Set Site) :=
    hp.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have h1 := abs_mean_far_le (J := link β p) (S := S) (a := push p w) (b := push p w') (c := d)
    (p := pole i) (q := pole j) (r := pole k) link_symm (link_nonneg hβ) (Duration.push_nonneg p hw)
    (Duration.push_nonneg p hw')
    (push_box (hp.mono (Finset.coe_subset.mpr (Finset.union_subset_union_right
      Finset.subset_union_left))) hwr)
    (push_box (hp.mono (Finset.coe_subset.mpr (Finset.union_subset_union_right
      Finset.subset_union_right))) hwr') (axis_frame hij hik hjk)
    (g := fun η => g (extendPeriod p η)) (hg.comp (continuous_extendPeriod N p))
    (fun η η' h => hgr _ _ fun x hx => h (p x)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem p (Finset.mem_coe.mp hx))))
    fun η => (hle _).trans_eq (by rw [view, view, diff_push hb])
  have cs : Continuous fun σ : SpinConfiguration N => scene r c i j k (look r σ) :=
    continuous_scene.comp (continuous_look r)
  have cq (w : Window) (e : SpinSpace N) : Continuous fun σ : SpinConfiguration N =>
      scene r c i j k (look r σ) * torusGuess β p r w e (look r σ) ^ 2 :=
    cs.fun_mul (((torusGuess β p r w e).continuous.comp (continuous_look r)).fun_pow 2)
  have cf : Continuous fun σ : SpinConfiguration N => g σ * far i j w w' σ := by
    simp only [far_eq]
    exact hg.fun_mul (((continuous_signal _ _).fun_mul (continuous_signal _ _)).fun_sub
      ((continuous_signal _ _).fun_mul (continuous_signal _ _)))
  have hi (w : Window) (e : SpinSpace N) :=
    integrable_of_compact (cq w e) (torusState N β p).toMeasure
  rw [← integral_add (hi _ _) (hi _ _), ← integral_add ((hi _ _).fun_add (hi _ _)) (hi _ _),
    ← integral_add (((hi _ _).fun_add (hi _ _)).fun_add (hi _ _)) (hi _ _), integral_torus cf,
    integral_torus ((((cq _ _).fun_add (cq _ _)).fun_add (cq _ _)).fun_add (cq _ _))]
  simp only [load_push] at h1
  simp only [far_eq]
  refine h1.trans_eq (congrArg (24 * mean (spins (link β p) 0) ·) (funext fun η => ?_))
  have h2 : sight S d (pole i) (pole j) (pole k) η =
      sight (box r) c (pole i) (pole j) (pole k) (extendPeriod p η) := by
    simp only [sight, view, S, d, diff_push hb]
  rw [h2, reach]
  simp only [torusGuess_look hb, scene_look, S]
  ring

/-- The pairing with one reading of a frame. -/
theorem integral_view_le {θ : ℝ} (hc : ∀ x y, c x y = c y x)
    (hθ : ∀ (u v : SpinSpace N) (l : Fin N), ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 →
      ∫ σ, min 1 |quad (box r) c u v σ| *
        (predict ν r w l σ ^ 2 + predict ν r w' l σ ^ 2) ∂ν.toMeasure ≤ θ)
    {u v : SpinSpace N} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (l : Fin N) :
    ∫ σ, view (box r) c u v σ * (predict ν r w l σ ^ 2 + predict ν r w' l σ ^ 2) ∂ν.toMeasure ≤
      2 * θ := by
  have h1 := hθ (half u v) (half u (-v)) l (norm_half hu hv huv)
    (norm_half hu (by rw [norm_neg, hv]) (by rw [inner_neg_right, huv, neg_zero])) (inner_half hu hv)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 zero_le_two)
  rw [← integral_const_mul]
  have hM (w : Window) : Integrable (fun σ => predict ν r w l σ ^ 2) ν.toMeasure := by
    rw [predict_eq]
    exact (((continuous_signal w (pole l)).memLp_of_hasCompactSupport
      (.of_compactSpace _)).condExp one_le_two).integrable_sq
  have hq : Continuous fun σ : SpinConfiguration N =>
      min 1 |quad (box r) c (half u v) (half u (-v)) σ| := by
    have h (u : SpinSpace N) (x : Site) : Continuous fun σ : SpinConfiguration N =>
        ⟪u, (σ x).val⟫_ℝ := continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x))
    exact continuous_const.min (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_const.mul ((h _ x).mul (h _ y))).abs
  refine integral_mono_of_nonneg (ae_of_all _ fun σ => mul_nonneg (small_nonneg _) (by positivity))
    ((((hM w).fun_add (hM w')).bdd_mul (c := 1) hq.aestronglyMeasurable (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _)).const_mul 2) (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [view, quad_half _ hc]
  refine (small_le _).trans ?_
  rw [abs_mul, abs_two]
  have h0 := abs_nonneg (quad (box r) c (half u v) (half u (-v)) σ)
  rcases le_total 1 |quad (box r) c (half u v) (half u (-v)) σ| with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by norm_num)
  · rw [min_eq_right h]
    exact min_le_right _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination
end
