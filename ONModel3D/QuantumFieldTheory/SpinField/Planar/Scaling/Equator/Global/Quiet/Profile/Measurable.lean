module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Reading
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! The magnetic profile is a measurable function of the curvature. The
lattice field on a test is a sum over the sites, so it depends measurably
on every family of tests whose values depend measurably on a parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Response (mesh)
open Sphere
open Sphere.Probe (mean partition field)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

private theorem field_measurable (hS : IsRawField S) (z : Collision.UnitFn) (a : Spacing)
    {Q : ℝ → RealTest} (hQ : ∀ x, Measurable fun s => Q s x) :
    Measurable fun p : ℝ × SpinConfiguration 2 => field (Q p.1) ((z a).val • S a p.2) := by
  have hs (p : ℝ × SpinConfiguration 2) := ((hS a).2 p.2 (componentTest 0 (Q p.1))).mul_left (z a).val
  refine measurable_of_tendsto_metrizable' atTop (f := fun (Ω : Finset Site)
    (p : ℝ × SpinConfiguration 2) => ∑ x ∈ Ω, (z a).val * ((a.val^3 * 1) *
      ⟪componentTest 0 (Q p.1) (fun i => a.val * (x i : ℝ)),(p.2 x).val⟫_ℝ)) (fun Ω => ?_) ?_
  · refine Finset.measurable_sum _ fun x _ => measurable_const.mul (measurable_const.mul ?_)
    have he (p : ℝ × SpinConfiguration 2) :
        ⟪componentTest 0 (Q p.1) (fun i => a.val * (x i : ℝ)),(p.2 x).val⟫_ℝ =
          Q p.1 (fun i => a.val * (x i : ℝ)) * (p.2 x).val 0 := inner_componentTest _ _ _ _
    simp only [he]
    refine ((hQ _).comp measurable_fst).mul ?_
    exact (Stress.Fixed.Gap.Screen.Dose.coord x).continuous.measurable.comp measurable_snd
  · exact tendsto_pi_nhds.mpr fun p => hs p

theorem mean_measurable (hS : IsRawField S) (z : Collision.UnitFn) (a : Spacing)
    {Q F : ℝ → RealTest} (hQ : ∀ x, Measurable fun s => Q s x)
    (hF : ∀ x, Measurable fun s => F s x) : Measurable fun s => mean (law ν S z a) (Q s) (F s) := by
  have hm : Measurable fun σ => (z a).val • S a σ := (hS a).1.const_smul (z a).val
  have h₁ := field_measurable hS z a hQ
  have h₂ := field_measurable hS z a hF
  have he (g : Field 2 → ℝ) (hg : Continuous g) : ∫ ω, g ω ∂(law ν S z a).toMeasure =
      ∫ σ, g ((z a).val • S a σ) ∂ν.toMeasure := by
    rw [law,ProbabilityMeasure.toMeasure_map]
    exact integral_map hm.aemeasurable hg.aestronglyMeasurable
  have hc (q : RealTest) := Probe.continuous_field q
  have e₁ (q f : RealTest) := he (fun ω => field f ω * exp (field q ω)) ((hc f).mul (hc q).rexp)
  have e₂ (q : RealTest) := he (fun ω => exp (field q ω)) (hc q).rexp
  simp only [mean,partition,e₁,e₂]
  refine Measurable.div ?_ ?_
  · exact ((h₂.mul h₁.exp).stronglyMeasurable.integral_prod_right' (ν := ν.toMeasure)).measurable
  · exact (h₁.exp.stronglyMeasurable.integral_prod_right' (ν := ν.toMeasure)).measurable

theorem magnetic_measurable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (t : ℝ)
    {R : ℝ → ℝ} (hR : ∀ s, 0 < R s) (hm : Measurable R) : Measurable (magnetic hν S t R hR) := by
  let Q (s : ℝ) : RealTest := if hs : 0 < s then front hν t hs.le (hR s) else 0
  let F (s : ℝ) : RealTest := if hs : 0 < s then cap hν t hs.le else 0
  have hchord (x : Point 2) : Measurable fun s => chord s x := by unfold chord; fun_prop
  have hgain (x : Point 2) : Measurable fun s => gain ν t (chord s x) := by
    unfold gain
    exact (((hchord x).pow_const 3).inv).mul (measurable_const.div
      ((amp_smooth hν).continuous.measurable.comp (measurable_const.add
        (measurable_log.comp (hchord x)))))
  have hside : Measurable side := by unfold side; fun_prop
  have hbend : Measurable bend := by unfold bend; exact measurable_id.div (hside.pow_const 2)
  have hflat (x : Point 2) : Measurable fun s => flatWeight 3 (bend s) (side s • x) := by
    have hr (s : ℝ) : radius (side s • x) = side s * radius x :=
      Stress.Geometry.radius_smul (side_pos s).le x
    unfold flatWeight
    simp only [hr,sub_self,neg_zero,rpow_zero,one_mul]
    exact smoothTransition.continuous.measurable.comp (measurable_const.sub
      (((hside.mul_const _).pow_const 2).div (measurable_const.add
        ((hbend.mul ((hside.mul_const _).pow_const 2)).div_const 4))))
  have piece {A : ℝ → RealTest} {g : ℝ → ℝ} {x : Point 2} (hg : Measurable g)
      (h₁ : ∀ s, 0 < s → A s x = g s) (h₀ : ∀ s, ¬ 0 < s → A s x = 0) : Measurable fun s => A s x := by
    have he : (fun s => A s x) = fun s => if 0 < s then g s else 0 := by
      funext s
      split
      · next h => exact h₁ s h
      · next h => exact h₀ s h
    rw [he]
    exact Measurable.ite measurableSet_Ioi hg measurable_const
  have hQ (x : Point 2) : Measurable fun s => Q s x := by
    refine piece (g := fun s => gain ν t (chord s x) * smoothTransition (2-radius x^2/R s^2))
      ((hgain x).mul (smoothTransition.continuous.measurable.comp
      (measurable_const.sub (measurable_const.div (hm.pow_const 2))))) (fun s hs => ?_) fun s hs => ?_
    · dsimp only [Q]
      rw [dite_eq_left hs,front_apply]
    · dsimp only [Q]
      rw [dite_eq_right hs]
      rfl
  have hF (x : Point 2) : Measurable fun s => F s x := by
    refine piece (g := fun s => gain ν t (chord s x) * flatWeight 3 (bend s) (side s • x))
      ((hgain x).mul (hflat x)) (fun s hs => ?_) fun s hs => ?_
    · dsimp only [F]
      rw [dite_eq_left hs,cap_apply]
    · dsimp only [F]
      rw [dite_eq_right hs]
      rfl
  have hmass : Measurable flatMass := by
    have hj : Measurable fun p : ℝ × Point 2 => flatWeight 0 p.1 p.2 := by
      have hr : Measurable fun x : Point 2 => radius x^2 := smooth_radius.continuous.measurable
      unfold flatWeight
      have hd : Measurable fun p : ℝ × Point 2 => 1+p.1*radius p.2^2/4 :=
        measurable_const.add ((measurable_fst.mul (hr.comp measurable_snd)).div_const 4)
      exact (hd.pow_const _).mul (smoothTransition.continuous.measurable.comp
        (measurable_const.sub ((hr.comp measurable_snd).div hd)))
    exact (hj.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hpole : pole hν S t R hR = fun s => mean (actual ν S t) (Q s) (F s) := by
    funext s
    unfold pole
    dsimp only [Q,F]
    split_ifs with hs
    · rfl
    · simp [mean]
  unfold magnetic capVolume
  rw [hpole]
  exact measurable_const.mul ((mean_measurable hS _ _ hQ hF).div
    (((hside.pow_const 3).inv).mul (hmass.comp hbend)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
