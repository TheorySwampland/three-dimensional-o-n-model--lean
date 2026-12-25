module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Sign
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! One pendant which has not been read, moderate.md, section 4. It has the single
neighbour in the lattice, so its law is a one-site weight averaged over the law of
the neighbour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b : Fin N}

theorem continuous_spin (k : Fin N) : Continuous fun t : Spin N => t.val k :=
  (PiLp.continuous_apply 2 _ k).comp continuous_subtypeVal

/-- The energy of one pendant next to the lattice spin `r`. -/
def tilt (a b : Fin N) (s h : ℝ) (r t : Spin N) : ℝ :=
  ⟪r.val, t.val⟫_ℝ + h * t.val a + s * planar a b t

theorem continuous_planar : Continuous (planar (N := N) a b) :=
  ((continuous_spin a).pow 2).add ((continuous_spin b).pow 2)

theorem continuous_tilt (s h : ℝ) {X : Type*} [TopologicalSpace X] {f g : X → Spin N}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => tilt a b s h (f y) (g y) :=
  (((continuous_subtypeVal.comp hf).inner (𝕜 := ℝ) (continuous_subtypeVal.comp hg)).add
    (continuous_const.mul ((continuous_spin a).comp hg))).add
      (continuous_const.mul (continuous_planar.comp hg))

variable (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (x : T)

/-- The easy-plane energy of the other pendants. -/
def others (σ : Vertex T → Spin N) : ℝ := s * ∑ y ∈ Finset.univ.erase x, planar a b (σ (.inr y))

/-- The energy without the pendant at `x`. -/
def rest : (Vertex T → Spin N) → ℝ :=
  Large.Plane.energy a source (sink p) (Function.update (strength β) (.inr x) 0)
    (Function.update (load h) (.inr x) 0) (others a b s x)

omit [AddCommGroup T] in
theorem continuous_others : Continuous (others (N := N) a b s x) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_planar.comp (continuous_apply _))

theorem continuous_rest : Continuous (rest β p a b s h x) :=
  Large.Plane.continuous_energy (continuous_others a b s x)

theorem rest_eq (σ : Vertex T → Spin N) : rest β p a b s h x σ =
    ∑ e : T × Fin 3, β * ⟪(σ (.inl e.1)).val, (σ (.inl (Large.target p e))).val⟫_ℝ +
      ∑ y ∈ Finset.univ.erase x, ⟪(σ (.inl y)).val, (σ (.inr y)).val⟫_ℝ +
      h * ∑ y ∈ Finset.univ.erase x, (σ (.inr y)).val a + others a b s x σ := by
  have h1 (e : T × Fin 3) : Function.update (strength β) (.inr x) 0 (.inl e) = β :=
    Function.update_of_ne (by simp) _ _
  have h2 (y : T) : Function.update (strength β) (.inr x) 0 (.inr y : Bond T) =
      if y = x then 0 else 1 := by
    by_cases hy : y = x
    · subst hy
      simp
    · rw [Function.update_of_ne (by simpa using hy)]
      simp [strength, hy]
  have h3 (y : T) : Function.update (load h) (.inr x) 0 (.inl y : Vertex T) = 0 :=
    Function.update_of_ne (by simp) _ _
  have h4 (y : T) : Function.update (load h) (.inr x) 0 (.inr y : Vertex T) =
      if y = x then 0 else h := by
    by_cases hy : y = x
    · subst hy
      simp
    · rw [Function.update_of_ne (by simpa using hy)]
      simp [load, hy]
  have h5 (f : T → ℝ) (c : ℝ) : ∑ y, (if y = x then 0 else c) * f y =
      c * ∑ y ∈ Finset.univ.erase x, f y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Finset.mul_sum]
    simp only [ite_true, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun y hy => by rw [ite_eq_right (Finset.ne_of_mem_erase hy)]
  simp only [rest, Large.Plane.energy, exchange, projection, Fintype.sum_sum_type, h1, h2, h3, h4,
    h5, zero_mul, Finset.sum_const_zero, zero_add, one_mul]
  rfl

theorem pendant_eq (σ : Vertex T → Spin N) : pendantAction β p a b s h σ =
    rest β p a b s h x σ + tilt a b s h (σ (.inl x)) (σ (.inr x)) := by
  simp only [pendantAction, exchange, Fintype.sum_sum_type, rest_eq, others, tilt]
  rw [← Finset.add_sum_erase Finset.univ (fun y => (σ (.inr y)).val a) (Finset.mem_univ x),
    ← Finset.add_sum_erase Finset.univ (fun y => planar a b (σ (.inr y))) (Finset.mem_univ x),
    ← Finset.add_sum_erase Finset.univ (fun y : T => strength β (.inr y : Bond T) *
      ⟪(σ (source (.inr y))).val, (σ (sink p (.inr y))).val⟫_ℝ) (Finset.mem_univ x)]
  simp only [strength, source, sink, Sum.elim_inl, Sum.elim_inr, one_mul]
  ring

theorem rest_update (σ : Vertex T → Spin N) (t : Spin N) :
    rest β p a b s h x (Function.update σ (.inr x) t) = rest β p a b s h x σ := by
  have h1 (y : T) : Function.update σ (.inr x) t (.inl y) = σ (.inl y) :=
    Function.update_of_ne (by simp) _ _
  have h2 (y : T) (hy : y ∈ Finset.univ.erase x) :
      Function.update σ (.inr x) t (.inr y) = σ (.inr y) :=
    Function.update_of_ne (by simpa using Finset.ne_of_mem_erase hy) _ _
  rw [rest_eq, rest_eq, others, others]
  simp only [h1]
  have h3 {f : T → Spin N → ℝ} : ∑ y ∈ Finset.univ.erase x,
      f y (Function.update σ (.inr x) t (.inr y)) =
        ∑ y ∈ Finset.univ.erase x, f y (σ (.inr y)) :=
    Finset.sum_congr rfl fun y hy => by rw [h2 y hy]
  rw [h3 (f := fun y q => ⟪(σ (.inl y)).val, q.val⟫_ℝ), h3 (f := fun _ q => q.val a),
    h3 (f := fun _ q => planar a b q)]

variable {a b} (hab : a ≠ b) (R : Finset (Vertex T)) (σ : Vertex T → Spin N)

/-- The averaged one-site weight at `t`. -/
def heap (t : Spin N) : ℝ :=
  ∫ τ, Real.exp (rest β p a b s h x τ) * Real.exp (tilt a b s h (τ (.inl x)) t)
    ∂sliceLaw hab R σ

theorem continuous_heap_kernel : Continuous fun q : Spin N × (Vertex T → Spin N) =>
    Real.exp (rest β p a b s h x q.2) * Real.exp (tilt a b s h (q.2 (.inl x)) q.1) :=
  Continuous.mul (Continuous.rexp ((continuous_rest β p a b s h x).comp continuous_snd))
    (Continuous.rexp (continuous_tilt s h ((continuous_apply (Sum.inl x)).comp continuous_snd)
      continuous_fst))

theorem continuous_heap : Continuous (heap β p s h x hab R σ) := by
  unfold heap
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := sliceLaw hab R σ)
      (f := fun (t : Spin N) (τ : Vertex T → Spin N) =>
        Real.exp (rest β p a b s h x τ) * Real.exp (tilt a b s h (τ (.inl x)) t))
      (continuous_heap_kernel β p s h x) isCompact_univ

/-- The law of an unread pendant is the averaged one-site weight. -/
theorem integral_pendant (hx : .inr x ∉ R) {F : Spin N → ℝ} (hF : Continuous F) :
    ∫ τ, F (τ (.inr x)) * Real.exp (pendantAction β p a b s h τ) ∂sliceLaw hab R σ =
      ∫ t, F t * heap β p s h x hab R σ t ∂sphereLaw N := by
  let G (τ : Vertex T → Spin N) : ℝ := F (τ (.inr x)) *
      Real.exp (rest β p a b s h x τ + tilt a b s h (τ (.inl x)) (τ (.inr x)))
  let K (τ : Vertex T → Spin N) (t : Spin N) : ℝ := F t *
      (Real.exp (rest β p a b s h x τ) * Real.exp (tilt a b s h (τ (.inl x)) t))
  have hc : Continuous G :=
    Continuous.mul (hF.comp (continuous_apply (Sum.inr x))) (Continuous.rexp
      (Continuous.add (continuous_rest β p a b s h x)
        (continuous_tilt s h (continuous_apply (Sum.inl x)) (continuous_apply (Sum.inr x)))))
  have hK : Continuous (Function.uncurry K) :=
    Continuous.mul (hF.comp continuous_snd) (Continuous.mul
      (Continuous.rexp ((continuous_rest β p a b s h x).comp continuous_fst))
      (Continuous.rexp (continuous_tilt s h ((continuous_apply (Sum.inl x)).comp continuous_fst)
        continuous_snd)))
  have hl (τ : Vertex T → Spin N) (t : Spin N) :
      Function.update τ (.inr x) t (.inl x) = τ (.inl x) :=
    Function.update_of_ne (by simp) _ _
  have hG (τ : Vertex T → Spin N) (t : Spin N) : G (Function.update τ (.inr x) t) = K τ t := by
    simp only [G, K, rest_update, Function.update_self, hl, Real.exp_add]
  have hi : Integrable (Function.uncurry K) ((sliceLaw hab R σ).prod (sphereLaw N)) :=
    hK.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ = ∫ τ, G τ ∂sliceLaw hab R σ := by simp only [G, pendant_eq β p a b s h x]
    _ = ∫ τ, ∫ t, K τ t ∂sphereLaw N ∂sliceLaw hab R σ := by
      rw [integral_resample hab R σ (.inr x) hc, siteLaw_of_notMem hab R σ hx]
      simp only [hG]
    _ = ∫ t, ∫ τ, K τ t ∂sliceLaw hab R σ ∂sphereLaw N := integral_integral_swap hi
    _ = _ := by simp only [K, integral_const_mul, heap]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end
