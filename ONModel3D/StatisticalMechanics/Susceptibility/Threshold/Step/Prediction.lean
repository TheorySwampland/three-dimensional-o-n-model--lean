module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Wall
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Wall
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Norm

/-! Local Gibbs replacements for two or three separate observations.
The same estimates apply to the ordinary expectation and to a remote
covariance. Only the reference law in the moment bound changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step

open MeasureTheory Synchronous PhaseDiagram Direction Determinant

abbrev Test := Reading →ₗ[ℝ] ℝ

/-- Linear functional with an exterior detector, restricted to the box T. -/
structure Observer (β : ℝ) (T : Finset Site) (L : Test) (ν : Direction.Law) (p : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ V : Reading, DependsOn V (T : Set Site) → |L V| ≤ C * moment ν p V
  replace : ∀ {A : Finset Site}, A ⊆ T → ∀ U W : Reading,
    DependsOn W (A : Set Site)ᶜ → L (predict β A U * W) = L (U * W)

variable {β C : ℝ} {T A B G : Finset Site} {L : Test} {ν : Direction.Law} {p : ℕ}
    {X Y Z : Reading}

theorem ordinary (β : ℝ) (T : Finset Site) (hp : 1 ≤ p) (hc : 1 ≤ C) :
    Observer β T (E (XY.freeState β)) (XY.freeState β) p C := by
  refine ⟨zero_le_one.trans hc, fun V _ => ?_, fun _ U W => predict_mul β U⟩
  have h₁ := Reverse.moment_pow (XY.freeState β) V (by decide : 0 < 1)
  simp only [pow_one] at h₁
  refine le_trans ?_ ((Reverse.moment_mono _ _ (Nat.cast_le.mpr hp)).trans
    (le_mul_of_one_le_left ENNReal.toReal_nonneg hc))
  rw [h₁]
  exact abs_integral_le_integral_abs

theorem depends_product {S : Set Site} (hx : DependsOn X S) (hy : DependsOn Y S) :
    DependsOn (X*Y) S := by
  intro σ τ h
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, hx h, hy h]

theorem remote {F : Frame} (hY : DependsOn F.Y (T : Set Site)ᶜ)
    (hc : 0 ≤ C) (h : ∀ V : Reading, DependsOn V (T : Set Site) →
      |F.ell β V| ≤ C * moment ν p V) :
    Observer β T (functional F β) ν p C := by
  refine ⟨hc,h,?_⟩
  intro A ha U W hw
  have hy : DependsOn F.Y (A : Set Site)ᶜ := hY.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr ha))
  simp only [functional_apply, Frame.ell, cov, mul_assoc, predict_mul β _ hw,
    predict_mul β _ (depends_product hw hy)]

/-- The neighborhood used by a conditional reading is contained in T. -/
structure Fits (T A : Finset Site) (X : Reading) : Prop where
  support : DependsOn X (A : Set Site)
  inside : neighborhood A ⊆ T

namespace Fits

theorem sub (h : Fits T A X) : A ⊆ T := (subset_neighborhood _).trans h.inside

theorem projected (h : Fits T A X) :
    DependsOn (predict β A X) (T : Set Site) :=
  predict_depends (h.support.mono (Finset.coe_subset.mpr h.sub)) h.inside

theorem outer (h : Fits T A X) (hs : Disjoint (neighborhood A) (neighborhood B)) :
    DependsOn X (B : Set Site)ᶜ :=
  h.support.mono fun _ hx hy => Finset.disjoint_left.mp hs
    (subset_neighborhood _ hx) (subset_neighborhood _ hy)

theorem face (h : Fits T A X) (hs : Disjoint (neighborhood A) (neighborhood B)) :
    DependsOn (predict β A X) (B : Set Site)ᶜ := by
  have hh : Fits (neighborhood A) A X := ⟨h.support, Finset.Subset.refl _⟩
  exact (hh.projected (β := β)).mono fun _ hx hy => Finset.disjoint_left.mp hs hx
    (subset_neighborhood _ hy)

end Fits

theorem Observer.pair (h : Observer β T L ν p C) (hx : Fits T A X) (hz : Fits T B Z)
    (hs : Disjoint (neighborhood A) (neighborhood B)) :
    L (predict β A X * predict β B Z) = L (X * Z) := by
  rw [h.replace hx.sub _ _ (hz.face hs.symm),mul_comm X,h.replace hz.sub _ _ (hx.outer hs),
    mul_comm]

theorem Observer.triple (h : Observer β T L ν p C) (hy : Fits T G Y) (hx : Fits T A X)
    (hz : Fits T B Z) (hs : Disjoint (neighborhood A) (neighborhood B))
    (ht : Disjoint (neighborhood G) (neighborhood A))
    (hu : Disjoint (neighborhood G) (neighborhood B)) :
    L (predict β G Y * (predict β A X * predict β B Z)) = L (Y * (X * Z)) := by
  rw [h.replace hy.sub _ _ (depends_product (hx.face ht.symm) (hz.face hu.symm)),mul_left_comm,
    h.replace hx.sub _ _ (depends_product (hy.outer ht) (hz.face hs.symm)),
    mul_comm Y, mul_left_comm X, h.replace hz.sub _ _ (depends_product
      (hx.outer hs) (hy.outer hu))]
  rw [mul_comm, mul_assoc, mul_left_comm]


theorem bound_product (ν : Direction.Law) (X Z : Reading) (p : ℕ) :
    moment ν p (X * Z) ≤ moment ν (↑(2*p : ℕ)) X * moment ν (↑(2*p : ℕ)) Z := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using moment_mul ν p X Z

theorem Observer.pair_le (h : Observer β T L ν p C) (hx : Fits T A X) (hz : Fits T B Z)
    (hs : Disjoint (neighborhood A) (neighborhood B)) :
    |L (X * Z)| ≤ C * (moment ν (↑(4*p : ℕ)) (predict β A X) *
      moment ν (↑(4*p : ℕ)) (predict β B Z)) := by
  rw [← h.pair hx hz hs]
  refine (h.bound _ (depends_product hx.projected hz.projected)).trans ?_
  exact mul_le_mul_of_nonneg_left ((bound_product ..).trans (mul_le_mul
    (Reverse.moment_mono _ _ (Nat.cast_le.mpr (by omega))) (Reverse.moment_mono _ _ (Nat.cast_le.mpr (by omega)))
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) h.nonneg

theorem Observer.triple_le (h : Observer β T L ν p C) (hy : Fits T G Y) (hx : Fits T A X)
    (hz : Fits T B Z) (hs : Disjoint (neighborhood A) (neighborhood B))
    (ht : Disjoint (neighborhood G) (neighborhood A))
    (hu : Disjoint (neighborhood G) (neighborhood B)) :
    |L (Y * (X * Z))| ≤ C * (moment ν (↑(4*p : ℕ)) (predict β G Y) *
      (moment ν (↑(4*p : ℕ)) (predict β A X) * moment ν (↑(4*p : ℕ)) (predict β B Z))) := by
  rw [← h.triple hy hx hz hs ht hu]
  refine (h.bound _ (depends_product hy.projected
    (depends_product hx.projected hz.projected))).trans ?_
  refine mul_le_mul_of_nonneg_left ((bound_product ..).trans (mul_le_mul
    (Reverse.moment_mono _ _ (Nat.cast_le.mpr (by omega))) ?_ ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) h.nonneg
  rw [show 4*p = 2*(2*p) from by omega]
  exact bound_product ..

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step
end
