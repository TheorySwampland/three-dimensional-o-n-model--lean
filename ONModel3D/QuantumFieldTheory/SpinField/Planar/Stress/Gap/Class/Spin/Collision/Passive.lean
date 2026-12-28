module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Passive.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Passive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Charge

/-!
# The passive annular moment is a single lattice sweep

Choose the sweep with a fixed positive cutoff. The empty charge law
then compares that cutoff with every rescaled test, including the
negative dilations in the reversed diagram.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Multiple.Expansion.Window.Table (ringRegion ring_compact ringRegion_neg)
open Grading (Action)
open Tier.Ward (Velocity)
open Stress.Collision
open Tower.Charge (Isolates Adjoins charge Empty)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ κ : Fin 3 × Fin 3 → ι} {b : ι} {ρ : E → ι} {F : Fin 3 → Fin 3 → E}
    {r t : ℝ} {g : RealTest} {u : Point 2}

open Shell.Visitor (Schedule)
open Construction.Response (mesh)
open Multiple.Expansion.Window (killing_mulVec)

theorem oriented_isolates (hg : HasCompactSupport ⇑g)
    (h₀ : ∀ x, radius x < 1/8 → g x = 1) (h₁ : ∀ x, 1/4 < radius x → g x = 0)
    (ht : t ≠ 0) (ht' : |t| ≤ 1) :
    Isolates (![0,axis 2] : Config 2 2) 0 (resize t g) := by
  have hcont : Continuous (fun x : Point 2 => radius (t⁻¹ • x)) :=
    Geometry.continuous_radius.comp (show Continuous (fun x : Point 2 => t⁻¹ • x) by fun_prop)
  refine ⟨resize_smooth .., resize_compact ht hg, ?_, ?_⟩
  · change resize t g =ᶠ[𝓝 (0 : Point 2)] fun _ => 1
    refine ((hcont.tendsto 0).eventually_lt_const ?_).mono fun x hx => h₀ _ hx
    simp [radius]
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  change resize t g =ᶠ[𝓝 (axis 2 : Point 2)] fun _ => 0
  exact ((hcont.tendsto (axis 2)).eventually_const_lt (far_axis ht ht')).mono fun x hx => h₁ _ hx

theorem oriented_torque (H : PointSource.Collection ι) (κ τ : Fin 3 × Fin 3 → ι)
    (b : ι) (ht : t ≠ 0) (g : RealTest) (R : Tensor) (k l : Fin 3) :
    torque (oriented H κ τ b t) g R k l =
      charge H κ ![τ (k,l),b] ![0,axis 2] R.mulVec (resize t g) := by
  rw [charge_scaled H κ _ _ _ R.mulVec g ht (fun _ => Matrix.mulVec_smul ..)]
  rfl

variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {N : ℕ → ℕ+} {σ : Fin 2 → ι} {θ : ι → ι} {X : PointSource n}

theorem passive_torque (hm : Tower.Charge.Magnetic.Matched ν z Δ B n N)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hw : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) N C)
    (hj : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hτ : ∀ q, (Y (τ q)).X = (PointSource.stress hn hs (Insertion.pair q)).X)
    (hθ : ∀ a j, (Y (θ a)).X j = Tower.flip ((Y a).X j))
    (hd : ∀ c, (Y (κ c)).Degree 3)
    (hi : ∀ c, (Y (κ c)).Invisible ν (magneticTests z)) (he : Empty H κ)
    (hb : (Y b).X = X.X)
    (hg : HasCompactSupport ⇑g)
    (h₀ : ∀ x, radius x < 1/8 → g x = 1) (h₁ : ∀ x, 1/4 < radius x → g x = 0)
    {R : Tensor} (hR : R.transpose = -R) (k l : Fin 3) :
    ∃ P : Sweep ν z Δ B X, ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
      torque (oriented H κ τ b t) g R k l = P.value := by
  have hV : ContDiff ℝ ∞ R.mulVec := R.mulVecLin.toContinuousLinearMap.contDiff
  have hK := killing_mulVec hR
  have hI := resize_isolates hg h₀ h₁ one_pos le_rfl
  obtain ⟨P,hP⟩ := hm.passive hν hS h hw hn hs hj hσ hτ hθ hd hi he hV hK
    (fun _ _ _ => Matrix.mulVec_smul ..) hI (k,l) b
  refine ⟨P.transport hb,fun t ht ht' => ?_⟩
  rw [oriented_torque _ _ _ _ ht]
  exact (he.equal hj _ standard_injective hV hK
    (oriented_isolates hg h₀ h₁ ht ht') hI).trans hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
