module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Four

/-! The four transverse legs of disorder/stiff (4), in the presence of both
fields. Each product on the right crosses between the two marked edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open LeeYang MvPolynomial
open FixedCenter.Large.Projection
open FixedCenter.Large.Radial (positive_X)
open ExternalField.Decay (graphAction)
open Stiffness.Slab (profile act_eq kernel_eq)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

/-- The product bound for arbitrary nonnegative background fields. -/
theorem product_graph {j k : Fin N} {J : E → ℝ} {w : V → Fin N → ℝ}
    (hjk : j ≠ k) (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w)
    (hj : ∀ x, w x j = 0) (hk : ∀ x, w x k = 0) (a b x y : V) :
    let T := ExternalField.Decay.pair j u v J w 0
    mean (graphAction u v J w 0)
      (fun σ => (σ a).val k * (σ b).val k * ((σ x).val j * (σ y).val j)) ∈
        Set.Icc 0 ((T a b + T a y) * (T x b + T x y)) := by
  intro T
  have ht (p q : V) : expect u v J w (X (p,j) * X (q,j)) = T p q := by
    rw [expect_apply]
    exact congrArg _ (funext fun σ => by simp)
  have he : expect u v J w (X (a,k) * X (b,k) * (X (x,j) * X (y,j))) =
      mean (graphAction u v J w 0)
        (fun σ => (σ a).val k * (σ b).val k * ((σ x).val j * (σ y).val j)) := by
    rw [expect_apply]
    exact congrArg _ (funext fun σ => by simp)
  rw [← he]
  refine ⟨expect_nonneg hJ hw (((positive_X _).mul (positive_X _)).mul
    ((positive_X _).mul (positive_X _))), ?_⟩
  simpa only [ht, one_mul] using
    weighted (u := u) (v := v) hjk hJ hw hj hk a b x y zero_le_one zero_le_one

/-- Applied to a single axial field, with no degree assumption on the graph. -/
theorem product_slab {i j k : Fin N} {J : E → ℝ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (hf : 0 ≤ f) (a b x y : V) :
    mean (Stiffness.Slab.act i u v J f)
      (fun σ => (σ a).val k * (σ b).val k * ((σ x).val j * (σ y).val j)) ∈
    Set.Icc 0 ((Stiffness.Slab.kernel i j u v J f a b + Stiffness.Slab.kernel i j u v J f a y) *
      (Stiffness.Slab.kernel i j u v J f x b + Stiffness.Slab.kernel i j u v J f x y)) := by
  have hw : 0 ≤ profile i f := fun x _ => ite_nonneg (hf x) le_rfl
  simp only [act_eq, kernel_eq]
  exact product_graph hjk u v hJ hw (Stiffness.Slab.profile_free hij)
    (Stiffness.Slab.profile_free hik) a b x y

theorem product (hf : 0 ≤ f) (a b x y : V) :
    mean (A.action f) (fun σ => (σ a).val A.k * (σ b).val A.k * ((σ x).val A.j * (σ y).val A.j)) ∈
      Set.Icc 0 ((A.T f a b + A.T f a y) * (A.T f x b + A.T f x y)) :=
  product_graph A.jk A.u A.v A.ferro (site_nonneg A hf) (Probe.free A f) (free_k A f) a b x y

/-- Only the two pairings between the clusters (a,x) and (b,y) enter. -/
theorem transverse_sqrt (hf : 0 ≤ f) (a b x y : V) :
    mean (A.action f) (fun σ => (σ a).val A.k * (σ b).val A.k * ((σ x).val A.j * (σ y).val A.j)) ≤
      (√(A.T f a b * A.T f x y) + √(A.T f a y * A.T f x b)) ^ 2 := by
  refine optimize (Probe.T_nonneg A f a b) (Probe.T_nonneg A f a y)
    (Probe.T_nonneg A f x b) (Probe.T_nonneg A f x y) fun r s hr hs => ?_
  have h := weighted (u := A.u) (v := A.v) A.jk A.ferro (site_nonneg A hf)
    (Probe.free A f) (free_k A f) a b x y hr hs
  have he : read A f (X (a,A.k) * X (b,A.k) * (X (x,A.j) * X (y,A.j))) =
      mean (A.action f)
        (fun σ => (σ a).val A.k * (σ b).val A.k * ((σ x).val A.j * (σ y).val A.j)) := by
    rw [read_apply]
    exact congrArg _ (funext fun σ => by simp)
  simpa only [read, ← he, ← read_T] using h

theorem transverse_le (hf : 0 ≤ f) (a b x y : V) :
    mean (A.action f) (fun σ => (σ a).val A.k * (σ b).val A.k * ((σ x).val A.j * (σ y).val A.j)) ≤
      2 * (A.T f a b * A.T f x y + A.T f a y * A.T f x b) := by
  refine (transverse_sqrt A hf a b x y).trans ?_
  have h1 := Real.sq_sqrt (mul_nonneg (Probe.T_nonneg A f a b) (Probe.T_nonneg A f x y))
  have h2 := Real.sq_sqrt (mul_nonneg (Probe.T_nonneg A f a y) (Probe.T_nonneg A f x b))
  linarith only [h1, h2, sq_nonneg (√(A.T f a b * A.T f x y) - √(A.T f a y * A.T f x b))]

/-- Sum-of-squares form for the cost of the fully transverse currents. -/
theorem transverse (hf : 0 ≤ f) (a b x y : V) :
    mean (A.action f) (fun σ => (σ a).val A.k * (σ b).val A.k * ((σ x).val A.j * (σ y).val A.j)) ∈
      Set.Icc 0 (A.T f a b ^ 2 + A.T f a y ^ 2 + A.T f x b ^ 2 + A.T f x y ^ 2) := by
  refine ⟨(product A hf a b x y).1, (transverse_le A hf a b x y).trans ?_⟩
  linarith only [sq_nonneg (A.T f a b - A.T f x y), sq_nonneg (A.T f a y - A.T f x b)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
