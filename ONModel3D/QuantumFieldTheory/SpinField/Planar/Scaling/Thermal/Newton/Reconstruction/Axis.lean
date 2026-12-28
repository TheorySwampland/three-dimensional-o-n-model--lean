module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Rigidity
import NonzeroQFT.AngularPeriod
import NonzeroQFT.AngularRigidity

/-! The cubic action on the moving rows gives a quarter-turn period. Strip
rigidity then propagates rotation invariance to separated configurations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom
open Critical.Rotation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (planeRotation planeRotation_orthogonal coordinatePlaneRotation_mulVec_left
    coordinatePlaneRotation_mulVec_right coordinatePlaneRotation_mulVec_other rotationTestCLM
    rotationTestCLM_apply rotationTestCLM_invariant_of_planeRotation_on
    rotationTestCLM_compact_separated planeConfigRotation planeRotation_zero
    planeConfigRotation_add rotationConfigEquiv_apply GenericProjectedConfig
    ae_genericProjectedConfig periodic_of_real_periodic entire_eq_of_quarterTurn_of_angular_bound)
open scoped Topology

variable {N : ℕ+} {ν : ℕ → ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {n : ℕ}

variable {K : Kernel N} {i j : Fin 3} {x : Config 2 n}

theorem Joint.odd (h : Joint ν a M)
    (hn : Odd n) (l : Fin n → Fin N) (f : Test 2 n) : M n l f = 0 := by
  have he := h.tendsto n l f
  have hz (k : ℕ) (x : Fin n → Site) := spinMoment_odd (h.rows k).symmetric hn l x
  simp only [jointSum_apply,jointWeight,hz,mul_zero,Complex.ofReal_zero,
    zero_mul,Finset.sum_const_zero] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

theorem Joint.quarter (h : Joint ν a M)
    (l : Fin n → Fin N) (i j : Fin 3) (hij : i ≠ j) (f : Test 2 n) :
    M n l (rotationTestCLM (planeRotation i j (Real.pi/2))
      (planeRotation_orthogonal hij _) f) = M n l f := by
  let ε (k : Fin 3) : ℤ := if k = i then -1 else 1
  refine h.cubic l (Equiv.swap i j) ε (by intro k; unfold ε; split <;> simp) f _ ?_
  intro x
  rw [rotationTestCLM_apply]
  apply congrArg f
  funext a k
  unfold ConstructiveQFT.Model.Ising3D.ScalingLimit.planeRotation
  rw [Real.cos_pi_div_two,Real.sin_pi_div_two]
  by_cases hki : k = i
  · subst k
    rw [coordinatePlaneRotation_mulVec_left hij]
    simp [ε]
  by_cases hkj : k = j
  · subst k
    rw [coordinatePlaneRotation_mulVec_right hij]
    simp [ε,hij.symm]
  rw [coordinatePlaneRotation_mulVec_other hki hkj,Equiv.swap_apply_of_ne_of_ne hki hkj]
  simp [ε,hki]

theorem Joint.quarter_ae (hd : Represents M K) (h : Joint ν a M)
    (l : Fin n → Fin N) (i j : Fin 3) (hij : i ≠ j) :
    ∀ᵐ x ∂volume, K n l (planeConfigRotation i j hij (Real.pi/2) x) = K n l x := by
  have he := (hd (throughWord l)).ae_rotation_invariant n (planeRotation i j (Real.pi/2))
    (planeRotation_orthogonal hij _) (fun g _ _ => h.quarter _ i j hij g)
  simpa only [throughWord_self,planeConfigRotation] using he

theorem Joint.quarter_chart (hd : ChartDensity M K) (h : Joint ν a M)
    (l : Fin n → Fin N) (i j : Fin 3) (hij : i ≠ j)
    {x : Config 2 n} (hx : x ∈ chart n) (hy : planeConfigRotation i j hij (Real.pi/2) x ∈ chart n) :
    K n l (planeConfigRotation i j hij (Real.pi/2) x) = K n l x :=
  chart_eq_of_ae (hd.continuous n l) (planeConfigRotation i j hij _).continuous
    (h.quarter_ae hd.represents l i j hij) hx hy

theorem Joint.of_plane (hd : Represents M K) (h : Joint ν a M)
    (hplane : ∀ k, Even k → PlaneInvariant K k) :
    SeparatedRotations M := by
  intro n l Q hQ hdet f hcomp hsep
  let u := throughWord l
  have hul : u n = l := throughWord_self l
  let P (k : ℕ) (g : Test 2 k) := HasCompactSupport ⇑g ∧
    Disjoint (tsupport ⇑g) (coincidenceLocus 2 k)
  rw [← hul]
  refine rotationTestCLM_invariant_of_planeRotation_on (fun k => M k (u k)) P
    (fun _ A hA _ hg => rotationTestCLM_compact_separated A hA hg.1 hg.2)
    ?_ n Q hQ hdet f ⟨hcomp,hsep⟩
  intro i j hij θ k g hg
  rcases Nat.even_or_odd k with he | ho
  · exact (hd u).rotation_invariant_of_ae k (planeRotation i j θ)
      (planeRotation_orthogonal hij _) ((hplane k he).ae (u k) i j hij θ) g hg.1 hg.2
  · exact (h.odd ho _ _).trans (h.odd ho _ _).symm

theorem Joint.generic (hstrip : SortedStrips K n) (hd : ChartDensity M K)
    (h : Joint ν a M)
    (l : Fin n → Fin N) (hij : i ≠ j) (hx : GenericProjectedConfig i j x) (θ : ℝ) :
    K n l (planeConfigRotation i j hij θ x) = K n l x := by
  let p (t : ℝ) : ℂ := K n l (planeConfigRotation i j hij t x)
  have hperiod : Function.Periodic p (Real.pi/2) := by
    intro t
    unfold p
    rw [add_comm t,planeConfigRotation_add]
    apply congrArg Complex.ofReal
    apply h.quarter_chart hd l i j hij (generic_chart hx hij t)
    rw [← planeConfigRotation_add]
    exact generic_chart hx hij _
  obtain ⟨F,C,hC,hF,hreal,hb⟩ := (hstrip.generic hd l hij hx).entire
    (by positivity : 0 < Real.pi/2) hperiod
  have hp : Function.Periodic (fun t : ℝ => F (t : ℂ)) (Real.pi/2) := by
    intro t
    exact (hreal _).trans ((hperiod t).trans (hreal _).symm)
  have hf := periodic_of_real_periodic
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF) hp
  have h0 := hreal 0
  simp only [Complex.ofReal_zero,planeConfigRotation,rotationConfigEquiv_apply,
    planeRotation_zero hij,Matrix.one_mulVec] at h0
  exact Complex.ofReal_injective ((hreal θ).symm.trans
    ((entire_eq_of_quarterTurn_of_angular_bound hC hF hf hb θ).trans h0))

theorem Joint.plane (hs : SortedStrips K n) (hd : ChartDensity M K)
    (h : Joint ν a M) : PlaneInvariant K n := by
  intro l i j hij θ x hx hy
  refine chart_eq_of_ae (hd.continuous n l) (planeConfigRotation i j hij θ).continuous ?_ hx hy
  exact (ae_genericProjectedConfig n i j hij).mono fun _ ha =>
    h.generic hs hd l hij ha θ

theorem Joint.separated (hd : ChartDensity M K) (h : Joint ν a M)
    (hstep : ∀ k : ℕ, PlaneInvariant K (2*k) → SortedStrips K (2*k+2)) :
    SeparatedRotations M := by
  apply h.of_plane hd.represents
  intro m hm
  obtain ⟨k,rfl⟩ := even_iff_exists_two_mul.mp hm
  clear hm
  induction k with
  | zero => exact planeInvariant_zero K
  | succ k ih =>
    rw [Nat.mul_succ]
    exact h.plane (hstep k ih) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
