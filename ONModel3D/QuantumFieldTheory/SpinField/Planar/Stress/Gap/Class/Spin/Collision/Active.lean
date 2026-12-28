module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Divergence.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Acts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Coordinate.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Chart

/-!
# The active annular moment

The cutoff has unit value at the first center and vanishes near the
spectator on the last axis. Its rescaling gives the same plane reading
at every positive subunit radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Grading (Action)
open Tier.Ward (Velocity)
open Stress.Collision (torque turn)
open Tower.Charge (Isolates Adjoins charge)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {R : Tower.Readings P} {A : Action P.carrier}
    {H : PointSource.Collection ι} {ρ : P.carrier → ι} {τ : Fin 3 × Fin 3 → ι}
    {r : ℝ} {g : RealTest}

theorem resize_isolates (hg : HasCompactSupport ⇑g)
    (h₀ : ∀ x, radius x < 1/8 → g x = 1) (h₁ : ∀ x, 1/4 < radius x → g x = 0)
    (hr : 0 < r) (hr' : r ≤ 1) :
    Isolates (![0,axis 2] : Config 2 2) 0 (resize r g) := by
  have hcont : Continuous (fun x : Point 2 => radius (r⁻¹ • x)) :=
    Geometry.continuous_radius.comp (show Continuous (fun x : Point 2 => r⁻¹ • x) by fun_prop)
  refine ⟨resize_smooth .., resize_compact hr.ne' hg, ?_, ?_⟩
  · change resize r g =ᶠ[𝓝 (0 : Point 2)] fun _ => 1
    refine ((hcont.tendsto 0).eventually_lt_const ?_).mono fun x hx => h₀ _ hx
    simp [radius]
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  change resize r g =ᶠ[𝓝 (axis 2 : Point 2)] fun _ => 0
  refine ((hcont.tendsto (axis 2)).eventually_const_lt ?_).mono fun x hx => h₁ _ hx
  rw [Geometry.radius_smul (inv_nonneg.mpr hr.le),WardFlux.Chart.radius_axis,mul_one]
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/4 < 1) (one_le_inv₀ hr |>.mpr hr')

omit [AddCommGroup E] [Module ℝ E] in
theorem direct_torque (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (ρ : E → ι) (F : Fin 3 → Fin 3 → E) (y : ι) (hr : 0 < r)
    (g : RealTest) (i j k l : Fin 3) :
    torque (direct H τ ρ F y r) g (turn i j) k l =
      charge H τ ![ρ (F k l),y] ![0,axis 2] (Velocity.M i j).field (resize r g) := by
  have hv (x : Point 2) : (Velocity.M i j).field (r • x) = r • (turn i j).mulVec x := by
    rw [Velocity.homogeneous,Velocity.degree,pow_one,Velocity.rotation]
    exact congrArg (r • ·) (WardFlux.Motion.J_apply i j x).symm
  rw [charge_scaled _ _ _ _ _ _ _ hr.ne' hv, abs_of_pos hr]
  rfl

variable {Y : ι → PointSource n} {j : ι}

theorem mirror_pair (R : Tower.Readings P) (hj : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X)
    (x y : P.carrier) (hy : (Y j).X = (Tower.reflected (P.quotient.source y)).X) :
    H 2 ![ρ x,j] ![0,axis 2] = P.quotient.plane 1 x y := by
  have ha : Function.Injective (![0,axis 2] : Config 2 2) :=
    Matrix.injective_pair_iff_ne.mpr (WardFlux.Chart.axis_ne 2).symm
  have hpos : (0:ℝ) < 1/2 := by norm_num
  have hp := twice_limit R.growing hpos
  have hs := P.quotient.plane_mirror hpos x y
  rw [show 2 * (1/2:ℝ) = 1 by norm_num, one_smul] at hp
  rw [show 2 * (1/2:ℝ) = 1 by norm_num] at hs
  let a := fun k => (![0,twice ⌊(1/2:ℝ)*n k⌋₊] : Fin 2 → Site)
  have ht : Tendsto (fun k => position (Response.mesh (n k)) ∘ a k) atTop
      (𝓝 (![0,axis 2] : Config 2 2)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · change Tendsto (fun k => position (Response.mesh (n k)) 0) atTop (𝓝 0)
      simp only [Tower.position_origin]
      exact tendsto_const_nhds
    exact hp
  have he := Tower.Charge.Coordinate.pair_limit hj (ρ x) j ha ht
  rw [hρ,hy] at he
  exact tendsto_nhds_unique he hs

theorem active_torque (R : Tower.Readings P) (hj : PointSource.Joint ν Y H)
    (hρ : ∀ x, (Y (ρ x)).X = (P.quotient.source x).X) (hA : Adjoins H τ ρ A)
    (hg : HasCompactSupport ⇑g)
    (h₀ : ∀ x, radius x < 1/8 → g x = 1) (h₁ : ∀ x, 1/4 < radius x → g x = 0)
    (F : Fin 3 → Fin 3 → P.carrier) (x : P.carrier)
    (hy : (Y j).X = (Tower.reflected (P.quotient.source x)).X)
    (hr : 0 < r) (hr' : r ≤ 1) (a b k l : Fin 3) :
    torque (direct H τ ρ F j r) g (turn a b) k l =
      P.quotient.plane 1 (A.M a b (F k l)) x := by
  have hi := resize_isolates hg h₀ h₁ hr hr'
  have hu : Function.Injective (withCenter (![axis 2] : Config 2 1)) :=
    Matrix.injective_pair_iff_ne.mpr (WardFlux.Chart.axis_ne 2).symm
  have he := hA (.M a b) (F k l) ![j] hu _ hi.smooth hi.compact hi.here
    (fun i => by fin_cases i; exact hi.there 1 (by decide))
  exact (direct_torque _ _ _ _ _ hr _ a b k l).trans
    (he.trans (mirror_pair R hj hρ _ x hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
