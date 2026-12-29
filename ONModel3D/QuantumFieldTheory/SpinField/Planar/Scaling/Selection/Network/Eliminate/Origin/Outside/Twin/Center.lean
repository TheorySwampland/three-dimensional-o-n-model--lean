module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Price.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A centered pair of positive deletion readings has arbitrarily
small covariance against all bounded Borel readings sufficiently far
outside the pair. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Filter MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Thermal.Exclusion.Detection.Mixing

local notation "Ω" => SpinConfiguration 2

/-- The infinite-volume exterior version of the wall prediction estimate. -/
private theorem exterior_prediction {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ E > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ X H : Observable,
      IsBoundedObservable X → DependsOn X (box t : Set Site) →
      IsBoundedObservable H → DependsOn H (box (8*t) : Set Site)ᶜ →
      (∀ σ, |H σ| ≤ 1) →
      |∫ σ, X σ * H σ ∂ν.toMeasure| ≤ E * prediction X t := by
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  obtain ⟨A,hA,ha⟩ := cost_outer ht
  refine ⟨C*A,mul_pos hC hA,?_⟩
  filter_upwards [ha,eventually_ge_atTop 2] with t ha' ht' X H hX hx hH hh hu
  let Y := gibbsAverage (box (t-1)) X
  have hY : IsBoundedObservable Y := hX.gibbsAverage _
  have hys : DependsOn Y (cubeWall t : Set Site) := wall_dependsOn (by omega) hX.1 hx
  have hf (σ : Ω) (η : Pattern 2 (box (t-1))) :
      H (fillRegion (box (t-1)) σ η) = H σ := by
    refine hh fun u hu => dite_eq_right fun he => hu ?_
    exact Critical.Cut.box_subset (by omega) he
  have he := integral_gibbsAverage_mul (free_isGibbs hν) hX hH hf
  obtain ⟨out,hout,_⟩ := exterior_bound hν (by omega : 0 < t) hC hA (hc t ht') ha' 0
  have hs (σ : Ω) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext u
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  have hh' : DependsOn H {u | u - (0 : Site) ∉ box (8*t)} := by
    intro σ τ hστ
    refine hh fun u hu => hστ u ?_
    change u - (0 : Site) ∉ box (8*t)
    rw [sub_zero]
    exact hu
  have hb := hout Y H hY hys hH hh'
  have hpred : (∫ σ, |Y σ| ∂(freeCube t).toMeasure) = prediction X t :=
    (prediction_wall hX.1 t).symm
  simp only [hs, hpred] at hb
  have hint : (∫ σ, |H σ| ∂out.toMeasure) ≤ 1 := by
    simpa using integral_mono (hH.integrable out).abs (integrable_const (1 : ℝ)) hu
  rw [← he]
  refine abs_integral_le_integral_abs.trans ?_
  simp only [abs_mul]
  exact hb.trans (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg hC.le hA.le) (prediction_nonneg _ _)) hint)

theorem twin_centered {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ D > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ K : ℕ, 4 ≤ K ∧ ∀ᶠ r : ℕ in atTop,
      ∀ p ≥ 16*(128*r+1), ∀ F : Observable, IsBoundedObservable F →
        DependsOn F (box (128*r+1) : Set Site) → (∀ σ, F σ ∈ Set.Icc (0 : ℝ) 1) →
        let X : Observable := fun σ => Deletion.normalized ν (64*r) σ * F σ
        let A := twin p X
        (∫ σ, A σ ∂ν.toMeasure) ≤ D ∧
          ∀ H : Observable, IsBoundedObservable H → DependsOn H (box (K*p) : Set Site)ᶜ →
            (∀ σ, |H σ| ≤ 1) →
            |(∫ σ, A σ * H σ ∂ν.toMeasure) -
              (∫ σ, A σ ∂ν.toMeasure) * ∫ σ, H σ ∂ν.toMeasure| ≤ ε := by
  obtain ⟨U,hU,hprice⟩ := priced_wide hν
  obtain ⟨B,hB,htwin⟩ := twin_price Current.bounded_twist
  obtain ⟨M,hM,hmean⟩ := Purify.mean_price Current.bounded_twist
  obtain ⟨E,hE,hext⟩ := exterior_prediction hν Current.bounded_twist
  let P := B^2*U^2
  have hP : 0 < P := by dsimp only [P]; positivity
  have hν₀ := free_unique hν NonGaussian.Threshold.free_at_chi
  have hνmean (Y : Observable) : Purify.mean Y = ∫ σ, Y σ ∂ν.toMeasure := by
    rw [hν₀]
    rfl
  refine ⟨M*P,mul_pos hM hP,?_⟩
  intro ε hε
  let η := ε/(E*P)
  have hη : 0 < η := div_pos hε (mul_pos hE hP)
  obtain ⟨m,hm,hcenter⟩ := Purify.centered_price Current.bounded_twist hη
  obtain ⟨n,hcenter⟩ := eventually_atTop.mp hcenter
  obtain ⟨k,hext⟩ := eventually_atTop.mp hext
  refine ⟨32*m,by omega,?_⟩
  filter_upwards [hprice,eventually_ge_atTop 1,eventually_ge_atTop n,eventually_ge_atTop k]
    with r hr hr₁ hrn hrk p hp F hF hf hu
  let s := 128*r+1
  let X : Observable := fun σ => Deletion.normalized ν (64*r) σ * F σ
  let A := twin p X
  let t := m*(4*p)
  obtain ⟨hX,hxs,_,hxp⟩ := hr F hF hf hu
  have hA := twin_bounded p hX
  have hAs := twin_support hxs (by omega : s ≤ p)
  have hAp : prediction A (4*p) ≤ P := by
    refine (htwin s (by omega) p hp X hX hxs).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (prediction_nonneg _ _) hxp 2) (sq_nonneg _)
  have hma := hmean (4*p) (by omega) A hA hAs
  rw [hνmean] at hma
  refine ⟨(le_abs_self _).trans (hma.trans (mul_le_mul_of_nonneg_left hAp hM.le)),?_⟩
  intro H hH hh hunit
  let a := ∫ σ, A σ ∂ν.toMeasure
  let Z := A - Purify.constant a
  have ht : 4*p ≤ t := Nat.le_mul_of_pos_left _ hm
  have hZ : IsBoundedObservable Z := hA.sub (Purify.bounded_constant _)
  have hz : DependsOn Z (box t : Set Site) :=
    fun _ _ h => congrArg (· - a) ((dependsOn_box_mono ht hAs) h)
  have hsmall := hcenter (4*p) (by omega) A hA hAs
  rw [hνmean] at hsmall
  have hpZ : prediction Z t ≤ η*P :=
    hsmall.trans (mul_le_mul_of_nonneg_left hAp hη.le)
  have hh' : DependsOn H (box (8*t) : Set Site)ᶜ := by
    have h : 8*t = (32*m)*p := by dsimp only [t]; ring
    rwa [h]
  have he := hext t (by omega) Z H hZ hz hH hh' hunit
  have hsplit : (∫ σ, Z σ * H σ ∂ν.toMeasure) =
      (∫ σ, A σ * H σ ∂ν.toMeasure) - a * ∫ σ, H σ ∂ν.toMeasure := by
    simp only [Z,Pi.sub_apply,Purify.constant,sub_mul]
    rw [integral_sub ((hA.mul hH).integrable _) ((hH.integrable _).const_mul _),
      integral_const_mul]
  change |(∫ σ, A σ * H σ ∂ν.toMeasure) - a * ∫ σ, H σ ∂ν.toMeasure| ≤ ε
  rw [← hsplit]
  refine he.trans ((mul_le_mul_of_nonneg_left hpZ hE.le).trans_eq ?_)
  calc
    E*(η*P) = η*(E*P) := by ring
    _ = ε := div_mul_cancel₀ _ (mul_pos hE hP).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
