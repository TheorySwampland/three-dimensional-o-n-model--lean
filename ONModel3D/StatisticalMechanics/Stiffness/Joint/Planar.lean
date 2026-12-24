module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Realize
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Residual
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Weights
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Amplitude
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Unit

/-! The joint limit of the current of one internal plane and the transverse spin
component in this plane, continuity/ordered-current.md, (2), and
continuity/stiffness.md, section 1. The plane is spanned by `X` and `Y`, the axis
`Y` is orthogonal to the magnetization, and the plane may be tilted against the
magnetization. The other spin components are unrestricted.

The manuscript transfers the proof from the planar model. It reads as follows.

1. Currents are sub-Gaussian by the comparison of partition functions with real
   twists at fixed components outside the plane. All limiting moments therefore
   exist along every ultrafilter of scales, and form a `System`: reflection
   positivity, stationarity, clustering, the local rotation identity, and the
   two-point function of the current on divergence-free tests from the response.
2. The current tested by a curl has zero reflected norm, so it has zero mean
   against fields on the other side of a plane. Moments are analytic under
   translations across gaps, hence this holds for all separated supports, also
   if the other points coincide.
3. At one coincidence of the curl with a further field the form is local. With a
   spin it is a multiple of the product of the tests, and vanishes on gradients.
   With a current it is a first order operator, antisymmetric in all indices and
   invariant under translations, and clustering at infinity makes it zero.
4. A curl against a power of a field is divided into tiles of size `ε`. Terms with
   two or more factors on one tile cost `ε^(7/2)`, so only single contractions
   remain. The local rotation identity gives the same rule for gradients, and
   curls and gradients are dense. This gives the Gaussian recursion for the
   moments. No separate induction over higher coincidences is needed.
5. The moments do not depend on the ultrafilter, so the full limit exists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open Amplitude (projector)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β ρ A : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {e X Y : Spin N}

/-- The contact coefficient of the current in the plane of two axes. -/
def planeContact (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (X Y : Spin N) : ℝ :=
  Ward.contact β ν (planeRotation X Y) (planeRotation X Y) 0

/-- The joint field of the current of a plane and of the spin along its second axis. -/
def planeField (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (X Y : Spin N) (r : Scale)
    (v : Test) (σ : SpinConfiguration N) : ℝ :=
  jointField β (planeRotation X Y) (magnetization ν) Y.val r v σ

/-- The limiting covariance in terms of the response `ρ` of the plane, the spin
amplitude `A` and the part `m` of the magnetization in the plane. -/
def planeCovariance (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (X Y : Spin N)
    (ρ m A : ℝ) (v w : Test) : ℝ :=
  covariance (planeContact β ν X Y - ρ) (planeContact β ν X Y) m A v w

variable (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) (hm : 0 < spontaneousMagnetization N β)
  (he : magnetization ν = spontaneousMagnetization N β • e.val) (hY : ⟪Y.val, e.val⟫_ℝ = 0)
  (hρ : HasResponse β ν (planeRotation X Y) (planeRotation X Y) ρ) (hA : HasSpinAmplitude ν e A)

include hβ hν he hY hρ in
theorem plane_systems : HasSystems β ν (planeRotation X Y) Y.val (planeContact β ν X Y - ρ)
    (planeContact β ν X Y) (spontaneousMagnetization N β * ⟪X.val, e.val⟫_ℝ) := by
  have h := hasSystems hβ hν (planeRotation_skew X Y) hρ Y.val
  have h1 : ⟪Y.val, planeRotation X Y (magnetization ν)⟫_ℝ =
      spontaneousMagnetization N β * ⟪X.val, e.val⟫_ℝ := by
    have h2 : planeRotation X Y e.val = ⟪X.val, e.val⟫_ℝ • Y.val - ⟪Y.val, e.val⟫_ℝ • X.val := rfl
    rw [he, map_smul, h2, hY, zero_smul, sub_zero, real_inner_smul_right, real_inner_smul_right]
    simp
  rwa [h1] at h

include hN hβ hν hm he hY hA in
theorem plane_spinPair : HasSpinPair ν Y.val A := by
  intro f g
  have h := tendsto_spin_pair hN hβ hν hm he hA Y.val f g
  have h1 : projector e Y.val Y.val = 1 := by
    rw [projector, hY, zero_mul, sub_zero]
    simp
  rwa [h1, mul_one] at h

include hN hβ hν hm he hY hρ hA

/-- Every joint field converges along all scales to a centered Gaussian variable, in
all moments and in all exponential means with a complex argument. -/
theorem plane_limit {v : Test} (hv : Compact v) :
    (∀ n : ℕ, Tendsto (fun r => ∫ σ, planeField β ν X Y r v σ ^ n ∂ν.toMeasure) atTop
      (𝓝 (∫ x, x^n ∂gaussianReal 0 (planeCovariance β ν X Y ρ
        (spontaneousMagnetization N β * ⟪X.val, e.val⟫_ℝ) A v v).toNNReal))) ∧
    ∀ z : ℂ, Tendsto (fun r => ∫ σ, Complex.exp (z * planeField β ν X Y r v σ) ∂ν.toMeasure) atTop
      (𝓝 (Complex.exp (planeCovariance β ν X Y ρ
        (spontaneousMagnetization N β * ⟪X.val, e.val⟫_ℝ) A v v * z^2 / 2))) :=
  ⟨(plane_systems hβ hν he hY hρ).tendsto_moment (plane_spinPair hN hβ hν hm he hY hA) hv,
    (plane_systems hβ hν he hY hρ).tendsto_cexp hβ hν (planeRotation_skew X Y)
      (plane_spinPair hN hβ hν hm he hY hA) hv⟩

/-- The covariance of two joint fields. -/
theorem plane_pair {v w : Test} (hv : Compact v) (hw : Compact w) :
    Tendsto (fun r => ∫ σ, planeField β ν X Y r v σ * planeField β ν X Y r w σ ∂ν.toMeasure) atTop
      (𝓝 (planeCovariance β ν X Y ρ (spontaneousMagnetization N β * ⟪X.val, e.val⟫_ℝ) A v w)) :=
  (plane_systems hβ hν he hY hρ).tendsto_pair (plane_spinPair hN hβ hν hm he hY hA) hv hw

omit hY hρ in
theorem amplitude_pos : 0 < A := by
  obtain ⟨B, hB, _, _, h⟩ := hasSpinAmplitude hN hβ hν (hasSpinSymbols hβ hν) e hm he
  rwa [hA.unique hN h]

/-- The residual current `J(u) - (m/A) Φ(-div u)` and the spin are independent in the
limit. The residual has the coefficient `c - ρ` on divergence-free tests and
`c - m²/A` on gradients, where the Newton pairing of the divergences is the square
norm of the gradient part. -/
theorem plane_independent {u : Fin 3 → RealTest} (hu : Compact u) {f : RealTest}
    (hf : HasCompactSupport (⇑f)) (s t : ℝ) :
    let m := spontaneousMagnetization N β * ⟪X.val, e.val⟫_ℝ
    Tendsto (fun r => ∫ σ, Real.exp (s * planeField β ν X Y r (residual (m/A) u) σ +
      t * spinField (magnetization ν) Y.val r f σ) ∂ν.toMeasure) atTop
        (𝓝 (Real.exp (((planeContact β ν X Y - ρ) * dot u u +
          (ρ - m^2/A) * newtonPair (div u) (div u)) * s^2 / 2) *
            Real.exp (A * newtonPair f f * t^2 / 2))) := by
  intro m
  have h := (plane_systems hβ hν he hY hρ).tendsto_independent hβ hν (planeRotation_skew X Y)
    (plane_spinPair hN hβ hν hm he hY hA) (amplitude_pos hN hβ hν hm he hA).ne' hu hf s t
  rwa [sub_sub_cancel] at h

/-- The same limit for weighted sums of currents whose weights are limits of smooth
tests in the square norm. -/
theorem plane_bondSum {P : Scale → Finset (Site × Fin 3)} {b : Scale → Site × Fin 3 → ℝ} {V : ℝ}
    (hb : IsApproximable (planeContact β ν X Y - ρ) (planeContact β ν X Y)
      (spontaneousMagnetization N β * ⟪X.val, e.val⟫_ℝ) A P b V) (t : ℝ) :
    Tendsto (fun r => ∫ σ, Real.exp (t * bondSum β (planeRotation X Y) (P r) (b r) σ)
      ∂ν.toMeasure) atTop (𝓝 (Real.exp (V * t^2 / 2))) :=
  (plane_systems hβ hν he hY hρ).tendsto_exp_bondSum hβ hν (planeRotation_skew X Y)
    (plane_spinPair hN hβ hν hm he hY hA) hb t

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
