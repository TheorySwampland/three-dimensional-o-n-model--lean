module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Defect

/-!
# The difference of a bond limit and a splitting kernel is neutral

Both kernels have radial vectors of energy two, the same symmetries and
the same unit charge on every magnetic word. Their difference is a
conserved vector without charge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (magneticExtension magneticExtension_conformal magneticExtension_spin)
open Stress.Geometry
open Stress.Insertion.Radial (boundedOrbit)
open Stress.Multiple.Expansion (Mode)
open Stress.Shear.Positive (Magnetic outside)
open Current.Insertion (turn exchange)
open Current.Lattice.Bound (IsLimit)
open Current.Lattice.Unique (Free Neutral VectorKernel)
open Current.Lattice.Contact (gradient)
open Current.Assembly (headed varied limit_ward)
open Current.SpinOne (vectorInsertion_of_mixed evenSpins_of_splitting)
open scoped Topology RealInnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {α : ℕ → Spacing} {G H : Mixed}
    {n : ℕ} {y : Config 2 n}

/-- The variation of one spin in a bond limit. -/
theorem limit_vary (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hα : Vanishing α) (hH : IsLimit ν z α H)
    (l : Fin n → Fin 2) (hy : Function.Injective y) (k : Fin n) :
    H n (varied (Current.spin ∘ l) k) y = turn (l k) * K n (exchange k l) y := by
  have hl := hH.spin_linear n (Current.spin ∘ l) y k
  have hv : vary ((Current.spin ∘ l) k) =
      .inl (turn (l k) • (Pi.single (Current.Insertion.flip (l k)) 1 : SpinVector)) := by
    simp only [Function.comp_apply, Current.spin, vary]
    congr 1
    generalize l k = a
    funext j
    fin_cases a <;> fin_cases j <;> simp [turn, Current.Insertion.flip]
  have hu : Function.update (Current.spin ∘ l) k
      (.inl (Pi.single (Current.Insertion.flip (l k)) 1 : SpinVector)) =
      Current.spin ∘ exchange k l := by
    rw [exchange, Function.comp_update]
    rfl
  rw [varied, hv]
  refine (hl.map_smul (turn (l k)) (Pi.single (Current.Insertion.flip (l k)) 1 : SpinVector)).trans ?_
  rw [hu, hH.magnetic hν hS h hα _ hy, smul_eq_mul]

theorem locally_constant {ξ : RealTest} {p : Point 2} (h : ∀ᶠ x in 𝓝 p, fderiv ℝ ⇑ξ x = 0) :
    ∃ c : ℝ, ∀ᶠ x in 𝓝 p, ξ x = c := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨ξ p, Filter.mem_of_superset (Metric.ball_mem_nhds p hr) fun x hx => ?_⟩
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected
    ξ.differentiable.differentiableOn (fun x hx => hb x hx) hx (Metric.mem_ball_self hr)

/-- The difference of the readings of two mixed kernels. -/
def gap (H G : Mixed) : VectorKernel := fun i n l x y =>
  H (n + 1) (single_label i l) (Fin.cons x y) - G (n + 1) (single_label i l) (Fin.cons x y)

private theorem cons_continuous (n : ℕ) :
    Continuous fun p : Point 2 × Config 2 n => (Fin.cons p.1 p.2 : Config 2 (n + 1)) :=
  continuous_fst.finCons (A := fun _ : Fin (n + 1) => Point 2) continuous_snd

theorem gap_neutral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) (hα : Vanishing α) (hH : IsLimit ν z α H)
    (hG : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (Current.spin ∘ l) x = K n l x) (hs : Multiple.HasSingleSplitting G Δ B) (hB : B ≠ 0)
    (h₁ : HasSpinOne (K 4) Δ B) : ∃ v : Fin 3 → Magnetic K Δ, Neutral K Δ (gap H G) v := by
  have hk := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hk
  have hJ := vectorInsertion_of_mixed hν hS h hG hm (evenSpins_of_splitting h hm hs)
  have hsim (i : Fin 3) (n : ℕ) (l : Fin n → Fin 2) (x : Point 2) (y : Config 2 n)
      (hy : Free x y) (b : Point 2) (t : ℝ) (ht : 0 < t) :
      G (n + 1) (single_label i l) (Fin.cons (t • x + b) fun k => t • y k + b) =
        t ^ (-(2 + n * Δ)) * G (n + 1) (single_label i l) (Fin.cons x y) :=
    hJ.similarity n l i x y (free_injective hy) b t ht
  choose v hv hv' using fun i => exists_vector hν hS h ht hc hα hH i
  choose w hw hw' using fun i => mixed_vector (i := i) hk hb hG hm fun n l y hy s hs => by
    have hf : Free (0 : Point 2) y := ⟨hy.1, outer_nonzero hy⟩
    have hq := hsim i n l 0 y hf 0 s⁻¹ (inv_pos.mpr hs.1)
    simp only [smul_zero, add_zero] at hq
    rw [Real.inv_rpow hs.1.le, ← Real.rpow_neg hs.1.le, neg_neg] at hq
    exact hq
  have hpoint (i : Fin 3) (n : ℕ) (l : Fin n → Fin 2) (x : Point 2) (y : Config 2 n)
      (hy : Free x y) (t : ℝ) (ht' : 0 < t) :
      H (n + 1) (single_label i l) (Fin.cons (t • x) (t • y)) =
        t ^ (-(2 + n * Δ)) * H (n + 1) (single_label i l) (Fin.cons x y) := by
    let u : Config 2 n := fun k => y k - x
    have hu : Free (0 : Point 2) u :=
      ⟨fun j k hjk => hy.1 (sub_left_injective hjk), fun k => sub_ne_zero.mpr (hy.2 k)⟩
    have e₁ := limit_translate hν hα hH (single_label i l) hu x
    have e₂ := limit_translate hν hα hH (single_label i l) (free_smul hu ht') (t • x)
    have e₃ := limit_scale hν hS h ht hc hα hH i l hu ht'
    have f₁ : (Fin.cons (0 + x) fun k => u k + x : Config 2 (n + 1)) = Fin.cons x y := by
      simp [u]
    have f₂ : (Fin.cons (0 + t • x) fun k => (t • u) k + t • x : Config 2 (n + 1)) =
        Fin.cons (t • x) (t • y) := by
      rw [zero_add]
      congr 1
      funext k
      simp only [u, Pi.smul_apply, smul_sub, sub_add_cancel]
    rw [f₁] at e₁
    rw [f₂] at e₂
    rw [e₂, e₃, e₁]
  refine ⟨fun i => v i - w i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t htu
    rw [map_sub, hv i t htu, hw i t htu, smul_sub]
  · intro i n l y hy ho
    rw [inner_sub_left, hv' i n l y ⟨hy, ho⟩, hw' i n l y ⟨hy, ho⟩]
    rfl
  · intro i n l x y hy b
    have hq := hsim i n l x y hy b 1 one_pos
    simp only [one_smul, Real.one_rpow, one_mul] at hq
    exact congrArg₂ (· - ·) (limit_translate hν hα hH (single_label i l) hy b) hq
  · intro i n l x y hy t ht'
    have hq := hsim i n l x y hy 0 t ht'
    simp only [add_zero] at hq
    change H (n + 1) (single_label i l) (Fin.cons (t • x) (t • y)) -
      G (n + 1) (single_label i l) (Fin.cons (t • x) (t • y)) = _
    rw [hpoint i n l x y hy t ht']
    refine (congrArg (_ - ·) hq).trans ?_
    exact (mul_sub _ _ _).symm
  · intro i j n l x y hy
    have he : (Fin.cons (Unique.flip j x) (Unique.flip j ∘ y) : Config 2 (n + 1)) =
        Unique.flip j ∘ (Fin.cons x y : Config 2 (n + 1)) := (Fin.comp_cons _ _ _).symm
    change H (n + 1) (single_label i l) (Fin.cons (Unique.flip j x) (Unique.flip j ∘ y)) -
      G (n + 1) (single_label i l) (Fin.cons (Unique.flip j x) (Unique.flip j ∘ y)) = _
    rw [he, limit_mirror hν hα hH i j l (free_injective hy), mixed_mirror hG i j l (free_injective hy)]
    exact (mul_sub _ _ _).symm
  · intro i n l
    refine ContinuousOn.sub (fun p hp => ?_) ?_
    · exact ((hH.analytic _ _ _ (free_injective hp)).continuousAt.comp
        (f := fun p : Point 2 × Config 2 n => (Fin.cons p.1 p.2 : Config 2 (n + 1)))
        (cons_continuous n).continuousAt).continuousWithinAt
    · exact (hG.correlations.smooth _ _).continuousOn.comp (cons_continuous n).continuousOn
        fun p hp => free_injective hp
  · intro n l y hy ξ hξ hd
    have hl (k : Fin n) := locally_constant (hd k)
    have hcH (i : Fin 3) (p : Point 2) (hp : ∀ k, p ≠ y k) :
        ContinuousAt (fun p => H (n + 1) (single_label i l) (Fin.cons p y)) p :=
      (hH.analytic _ _ _ (free_injective ⟨hy, fun k => (hp k).symm⟩)).continuousAt.comp
        (f := fun p : Point 2 => (Fin.cons p y : Config 2 (n + 1)))
        ((cons_continuous n).comp (continuous_id.prodMk continuous_const)).continuousAt
    have hcG (i : Fin 3) (p : Point 2) (hp : ∀ k, p ≠ y k) :
        ContinuousAt (fun p => G (n + 1) (single_label i l) (Fin.cons p y)) p :=
      ((hG.correlations.smooth _ _).continuousOn.continuousAt
        ((Stress.Fixed.Construction.isOpen_injective_config (n + 1)).mem_nhds
          (free_injective ⟨hy, fun k => (hp k).symm⟩))).comp
        (f := fun p : Point 2 => (Fin.cons p y : Config 2 (n + 1)))
        ((cons_continuous n).comp (continuous_id.prodMk continuous_const)).continuousAt
    have hφ (i : Fin 3) : Continuous (Insertion.slope ⇑ξ i) :=
      Current.Insertion.slope_continuous (ξ.smooth 1) i
    have hiH (i : Fin 3) := weight_integrable (hφ i) (Current.Insertion.slope_compact hξ i)
      (fun k => slope_locally (hl k) i) (hcH i)
    have hiG (i : Fin 3) := weight_integrable (hφ i) (Current.Insertion.slope_compact hξ i)
      (fun k => slope_locally (hl k) i) (hcG i)
    have e₁ : (∫ p, ∑ i, Insertion.slope ⇑ξ i p * H (n + 1) (single_label i l) (Fin.cons p y)) =
        ∑ k, ξ (y k) * (turn (l k) * K n (exchange k l) y) := by
      refine (limit_ward hν hH hα (Current.spin ∘ l) hy hξ hl).trans ?_
      exact Finset.sum_congr rfl fun k _ => by rw [limit_vary hν hS h hα hH l hy k]
    have e₂ := mixed_charge hν hS h hG hm hs hB h₁ l hy (ξ.smooth ⊤) hξ hl
    have e₃ : (∑ i, ∫ x, fderiv ℝ ⇑ξ x (Pi.single i 1) * gap H G i n l x y) =
        (∫ p, ∑ i, Insertion.slope ⇑ξ i p * H (n + 1) (single_label i l) (Fin.cons p y)) -
        ∫ p, ∑ i, Insertion.slope ⇑ξ i p * G (n + 1) (single_label i l) (Fin.cons p y) := by
      rw [integral_finsetSum _ fun i _ => hiH i, integral_finsetSum _ fun i _ => hiG i,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_sub (hiH i) (hiG i)]
      exact integral_congr_ae (.of_forall fun p => mul_sub _ _ _)
    rw [e₃, e₁, e₂, sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
