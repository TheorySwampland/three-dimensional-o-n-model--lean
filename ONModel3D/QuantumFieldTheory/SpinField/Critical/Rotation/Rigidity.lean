module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Sorting
import NonzeroQFT.AngularPeriod
import NonzeroQFT.AngularRigidity

/-! The signed quarter turn gives the real period on each generic
orbit. The strip gluing and angular rigidity theorems force constancy.
The induction starts with the empty word, so the same two-insertion
step handles the two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (planeRotation_zero planeConfigRotation planeConfigRotation_add rotationConfigEquiv_apply
    GenericProjectedConfig ae_genericProjectedConfig periodic_of_real_periodic
    entire_eq_of_quarterTurn_of_angular_bound)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}
  {n : ℕ} {K : Kernel N} {i j : Fin 3} {x : Config 2 n}

theorem SortedStrips.generic_invariant (hstrip : SortedStrips K n) (hd : ChartDensity M K)
    (h : JointConvergence ν a M L) (hc : HasCubicSymmetry ν)
    (l : Fin n → Fin N) (hij : i ≠ j) (hx : GenericProjectedConfig i j x) (θ : ℝ) :
    K n l (planeConfigRotation i j hij θ x) = K n l x := by
  let p (t : ℝ) : ℂ := K n l (planeConfigRotation i j hij t x)
  have hperiod : Function.Periodic p (Real.pi/2) := by
    intro t
    unfold p
    rw [add_comm t,planeConfigRotation_add]
    apply congrArg Complex.ofReal
    apply hd.quarter h hc l i j hij (generic_chart hx hij t)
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

theorem SortedStrips.plane (hs : SortedStrips K n) (hd : ChartDensity M K)
    (h : JointConvergence ν a M L) (hc : HasCubicSymmetry ν) : PlaneInvariant K n := by
  intro l i j hij θ x hx hy
  refine chart_eq_of_ae (hd.continuous n l) (planeConfigRotation i j hij θ).continuous ?_ hx hy
  exact (ae_genericProjectedConfig n i j hij).mono fun _ ha =>
    hs.generic_invariant hd h hc l hij ha θ

theorem planeInvariant_zero (K : Kernel N) : PlaneInvariant K 0 := by
  intro l i j hij θ x _ _
  exact congrArg (K 0 l) (Subsingleton.elim _ _)

theorem ChartDensity.separated (hd : ChartDensity M K) (h : JointConvergence ν a M L)
    (hc : HasCubicSymmetry ν) (hs : IsSpinSymmetric ν)
    (hstep : ∀ k : ℕ, PlaneInvariant K (2*k) → SortedStrips K (2*k+2)) :
    SeparatedRotations M := by
  apply hd.represents.separated_of_plane h hs
  intro m hm
  obtain ⟨k,rfl⟩ := even_iff_exists_two_mul.mp hm
  clear hm
  induction k with
  | zero => exact planeInvariant_zero K
  | succ k ih =>
    rw [Nat.mul_succ]
    exact (hstep k ih).plane hd h hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
