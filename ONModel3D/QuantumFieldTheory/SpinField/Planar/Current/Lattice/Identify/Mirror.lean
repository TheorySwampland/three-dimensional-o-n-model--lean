module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Motion

/-!
# Mirror signs of the two kernels

A limit of the bond and a conformal mixed kernel both change sign under
the reflection of the axis of the current and are invariant under the
reflections of the other two axes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Current.Lattice.Bound (IsLimit)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {z : Spacing → Spacing} {Δ : ℝ} {α : ℕ → Spacing} {G : Mixed}
    {n : ℕ} {i j : Fin 3} {y : Config 2 (n + 1)}

theorem flip_twice (j : Fin 3) (x : Point 2) : Unique.flip j (Unique.flip j x) = x := by
  funext k
  by_cases h : k = j
  · subst k
    simp [Unique.flip]
  · simp [Unique.flip, h]

theorem flip_continuous (j : Fin 3) : Continuous (Unique.flip j) :=
  continuous_id.update j (continuous_apply j).neg

/-- The sites of a word reflected on the lattice. -/
def mirrorSites (i j : Fin 3) (p : Fin (n + 1) → Site) : Fin (n + 1) → Site :=
  Fin.cons (turned i j (p 0)) fun k => axisReflection j 0 (p k.succ)

theorem correlation_mirror (hν : IsFreeBoundaryState betaChi ν) (z : Spacing → Spacing)
    (a : Spacing) (i j : Fin 3) (l : Fin n → Fin 2) (p : Fin (n + 1) → Site) :
    latticeCorrelation ν (observable z) a (single_label i l) p = (if i = j then -1 else 1) *
      latticeCorrelation ν (observable z) a (single_label i l) (mirrorSites i j p) := by
  have hw (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val := by
    have h : Continuous fun σ : SpinConfiguration 2 => σ x := continuous_apply x
    exact continuous_subtypeVal.comp h
  have hs (j : Fin 2) (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hw x)
  have hm : Measurable fun σ : SpinConfiguration 2 =>
      Current.bond betaChi i (p 0) σ * ∏ k, (σ (p k.succ)).val (l k) :=
    ((bond_continuous i (p 0)).mul (continuous_finsetProd _ fun k _ => hs (l k) _)).measurable
  rw [correlation_single, correlation_single, ← Stress.Fixed.Shell.integral_flip hν j 0 hm,
    mul_left_comm, ← integral_const_mul (if i = j then (-1 : ℝ) else 1)]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [bond_mirror, mul_assoc]
  rfl

theorem limit_mirror (hν : IsFreeBoundaryState betaChi ν) (hα : Vanishing α)
    (hG : IsLimit ν z α G) (i j : Fin 3) (l : Fin n → Fin 2) (hy : Function.Injective y) :
    G (n + 1) (single_label i l) (Unique.flip j ∘ y) =
      (if i = j then -1 else 1) * G (n + 1) (single_label i l) y := by
  have hf : Function.Injective (Unique.flip j) := (Function.Involutive.injective (flip_twice j))
  let p (k : ℕ) : Fin (n + 1) → Site := Scaling.Collision.cell (α k) ∘ y
  have hp : Tendsto (fun k => Stress.position (α k) ∘ p k) atTop (𝓝 y) :=
    Current.Lattice.Bound.tendsto_cell hα tendsto_const_nhds
  have hr (a : Spacing) (q : Site) :
      Stress.position a (axisReflection j 0 q) = Unique.flip j (Stress.position a q) := by
    funext m
    by_cases hm : m = j
    · subst m
      simp [Stress.position, axisReflection, Unique.flip]
    · simp [Stress.position, axisReflection, Unique.flip, hm]
  have hs (a : Spacing) (q : Site) : Stress.position a (turned i j q) =
      Unique.flip j (Stress.position a q) - if i = j then a.val • (Pi.single j 1 : Point 2) else 0 := by
    rw [← hr]
    funext m
    by_cases h : i = j
    · simp only [turned, Stress.position, h, ite_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_sub, mul_sub]
      congr 2
      by_cases hm : m = j
      · subst m
        simp
      · simp [hm]
    · simp [turned, Stress.position, h]
  have hq : Tendsto (fun k => Stress.position (α k) ∘ mirrorSites i j (p k)) atTop
      (𝓝 (Unique.flip j ∘ y)) := by
    refine tendsto_pi_nhds.mpr (Fin.cases ?_ fun m => ?_)
    · have h₀ : Tendsto (fun k => if i = j then (α k).val • (Pi.single j 1 : Point 2) else 0) atTop
          (𝓝 0) := by
        by_cases h : i = j
        · simp only [h, ite_true]
          have ha : Tendsto (fun k => (α k).val) atTop (𝓝 0) := hα
          simpa using ha.smul_const (Pi.single j 1 : Point 2)
        · simp only [h, ite_false]
          exact tendsto_const_nhds
      have h₁ := (((flip_continuous j).tendsto _).comp (tendsto_pi_nhds.mp hp 0)).sub h₀
      rw [sub_zero] at h₁
      exact h₁.congr fun k => (hs (α k) (p k 0)).symm
    · exact (((flip_continuous j).tendsto _).comp (tendsto_pi_nhds.mp hp m.succ)).congr fun k =>
        (hr (α k) (p k m.succ)).symm
  have h₁ := (hG.tendsto (single_label i l) hy hp).congr fun k =>
    correlation_mirror hν z (α k) i j l (p k)
  have h₂ := (hG.tendsto (single_label i l) (hf.comp hy) hq).const_mul (if i = j then (-1 : ℝ) else 1)
  have h₃ := tendsto_nhds_unique h₁ h₂
  rw [h₃, ← mul_assoc]
  by_cases h : i = j <;> simp [h]

theorem mixed_mirror (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (i j : Fin 3)
    (l : Fin n → Fin 2) (hy : Function.Injective y) :
    G (n + 1) (single_label i l) (Unique.flip j ∘ y) =
      (if i = j then -1 else 1) * G (n + 1) (single_label i l) y := by
  let Q : Frame 2 := Matrix.diagonal fun k => if k = j then -1 else 1
  let e : ℝ := if i = j then -1 else 1
  have he : e * e = 1 := by
    by_cases h : i = j <;> simp [e, h]
  have hQ (v : Point 2) : Q.mulVec v = Unique.flip j v := by
    funext k
    rw [Matrix.mulVec_diagonal]
    by_cases h : k = j
    · subst k
      simp [Unique.flip]
    · simp [Unique.flip, h]
  have ho : Q.transpose * Q = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    by_cases h : k = j <;> simp [h]
  have hs := hc.correlations.primary.similarity (n + 1) (single_label i l) y hy Q 0 1 ho one_pos
  have hx : (fun k => (1 : ℝ) • Q.mulVec (y k) + 0) = Unique.flip j ∘ y := by
    funext k
    rw [one_smul, add_zero, hQ]
    rfl
  have ha : Q.mulVec (axis i) = e • axis i := by
    rw [hQ]
    funext k
    by_cases h : k = j
    · subst k
      by_cases h' : i = j
      · subst i
        simp [Unique.flip, axis, e]
      · simp [Unique.flip, axis, e, h', Ne.symm h']
    · by_cases h' : i = j
      · subst i
        simp [Unique.flip, axis, e, h]
      · simp [Unique.flip, axis, e, h, h']
  have hl : ScalarCurrentKernel.transform Q ∘ (single_label i l : Fin (n + 1) → Label) =
      Function.update (single_label i l) 0 (.inr ((), e • axis i)) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [Function.update_self]
      exact congrArg (fun v => Sum.inr ((), v)) ha
    · rw [Function.update_of_ne (Fin.succ_ne_zero k)]
      rfl
  have hinj : Function.Injective (Unique.flip j ∘ y) := (Function.Involutive.injective (flip_twice j)).comp hy
  have hv := (hc.conserved (n + 1) (single_label i l) _ hinj 0 ()).1
  simp only [Function.update_eq_self] at hv
  rw [hx, hl, Real.one_rpow, one_mul] at hs
  have hu : Function.update (single_label i l) 0 (.inr ((), axis i)) = single_label i l :=
    Function.update_eq_self 0 (single_label i l)
  have hm := hv.map_smul e (axis i)
  rw [hu, smul_eq_mul, hs] at hm
  rw [hm, ← mul_assoc]
  change _ = e * e * _
  rw [he, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
