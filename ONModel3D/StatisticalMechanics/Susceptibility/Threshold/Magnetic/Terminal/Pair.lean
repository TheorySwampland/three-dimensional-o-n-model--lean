module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Terminal.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Terminal
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Induction.Sparse
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion.Factor

/-! At disjoint prediction walls the product of the two sixth moments
controls the new test. The two factors may have different decay rates.
Their total spin parity passes through prediction and translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Terminal

open MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed Planar.Stress.Fixed.Construction
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Displacement.Fold
open Planar.Stress.Fixed.Construction.Displacement.Posterior (Local)
open Planar.Stress.Fixed.Construction.Displacement.Odd (sixth)
open Planar.Scaling.Thermal
open Detect (Row Coupling)
open Detect.Displacement.Report (wall)
open Detect.Displacement.Posterior (normMoment)
open Shell (mirror)
open QFTInfra.LatticeMaximalCorrelation renaming shift → slide

variable {β C E D A Z : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {r s a b t l e : ℕ} {u v : Site} {X Y : Observable}

private theorem wall_sign (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r t : ℕ) (i : Fin 2) (a : ℕ) (σ τ : SpinConfiguration 2)
    (he : ∀ x, (τ x).val = -(σ x).val) :
    wall β t (factor ν r i a) τ = (-1:ℝ)^a * wall β t (factor ν r i a) σ := by
  by_cases h : Even a
  · have hm := (Motion.factor_local ν r i a).bounded.1
    rw [factor,ite_eq_left h] at hm ⊢
    rw [h.neg_one_pow,one_mul]
    exact Detect.Displacement.Fold.Internal.wall
      ((window_internal ν r (a/2) i).center ν) hm t (fun _ => true) σ τ fun x j => by
        rw [he]; rfl
  have ha := Nat.not_even_iff_odd.mp h
  let X : Synchronous.Reading := ⟨(window ν r i)^a, Motion.power_continuous ..⟩
  have hx : Direction.Signed false 0 X := ⟨Motion.power_odd ν r i ha,by simp⟩
  rw [factor,ite_eq_right h,ha.neg_one_pow,neg_one_mul]
  exact (hx.predict (Motion.power_local ν r i a).depends β t).spin σ τ he

private theorem test {W : Observable} (hw : Local r W)
    (ho : ∀ σ τ : SpinConfiguration 2, (∀ x, (τ x).val = -(σ x).val) → W τ = -W σ) :
    Test r (skew W) := by
  have hx := local_skew hw
  refine ⟨⟨hx.bounded,hx.depends,fun _ h => (Set.notMem_empty _ h).elim,
    fun ω => congrFun (flip_skew W) ω⟩,fun σ τ he => ?_⟩
  have hf : flip W τ = -flip W σ := ho (σ ∘ M) (τ ∘ M) fun x => he _
  rw [skew, Pi.sub_apply, Pi.sub_apply, ho σ τ he, hf, neg_sub_neg, neg_sub]

private theorem pair_moment [Coupling β] (hC : Detect.Displacement.Posterior.Costs β e C E)
    (ht : e ≤ t) (hu : u ∈ box l) (hv : v ∈ box l) (hd : 16*(t:ℝ) < dist u v)
    (hX : Local t X) (hY : Local t Y) (hD : 0 < D)
    (h : normMoment β t 6 X * normMoment β t 6 Y ≤ D * Z^6) :
    Detect.Displacement.Odd.moment β (t+l) (slide u X * slide v Y) ≤ ((1+C^2*D)*Z)^6 := by
  have hu' : u ∈ box (2*(t+l)) := Critical.Cut.box_subset (by omega) hu
  have hv' : v ∈ box (2*(t+l)) := Critical.Cut.box_subset (by omega) hv
  have he := hC.two ht (by omega : 2*t ≤ 2*(t+l)) hu' hv' hd (hX.magnitude 6) (hY.magnitude 6)
  have h₃ : Detect.Displacement.Odd.moment β (t+l) (slide u X * slide v Y) ≤
      C^2 * (normMoment β t 6 X * normMoment β t 6 Y) := by
    simpa only [Detect.Displacement.Odd.moment, sixth, normMoment, slide, Function.comp_apply,
      Pi.mul_apply, abs_mul, mul_pow, Posterior.magnitude, abs_pow, abs_abs] using he
  have h₄ : C^2*D ≤ (1+C^2*D)^6 := (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by decide))
  refine h₃.trans ((mul_le_mul_of_nonneg_left h (sq_nonneg C)).trans ?_)
  rw [← mul_assoc, mul_pow (1 + _)]
  exact mul_le_mul_of_nonneg_right h₄ (by positivity)

theorem pair (hν : Row β ν) (hC : Detect.Displacement.Posterior.Costs β e C E)
    (ht : e ≤ t) (hr : 3*r ≤ t) (hs : t+l < s) (hl : 8*t < l)
    (ho : Odd (a+b)) (hD : 0 < D) (hz : 0 < Z)
    (h : normMoment β t 6 (wall β t (factor ν (3*r) 0 a)) *
      normMoment β t 6 (wall β t (factor ν (3*r) 1 b)) ≤ D * Z^6)
    (he : Earlier β ν A r s) :
    mirror ν (skew (separated ν (3*r) l a b)) s ≤
      2 * (A * Direction.weight ν true (t+l) s * ((1+C^2*D)*Z)) := by
  have ht' : 0 < t := by have := hC.lower; omega
  have hu := neg_offset_mem l
  have hv := offset_mem l
  have hd := separation hl
  have hx := (Motion.factor_local ν (3*r) 0 a).mono hr
  have hy := (Motion.factor_local ν (3*r) 1 b).mono hr
  let W := slide (-offset l) (wall β t (factor ν (3*r) 0 a)) *
    slide (offset l) (wall β t (factor ν (3*r) 1 b))
  have hx' := Detect.Displacement.Posterior.Local.wall hx (β := β) ht'
  have hy' := Detect.Displacement.Posterior.Local.wall hy (β := β) ht'
  have hw : Local (t+l) W := (hx'.translate hu).mul (hy'.translate hv)
  have htest : Test (t+l) (skew W) := by
    refine test hw fun σ τ hστ => ?_
    have hf (u : Site) (i : Fin 2) (m : ℕ) :
        slide u (wall β t (factor ν (3*r) i m)) τ =
          (-1:ℝ)^m * slide u (wall β t (factor ν (3*r) i m)) σ :=
      wall_sign β ν _ _ _ _ (σ ∘ (u + ·)) (τ ∘ (u + ·)) fun x => hστ _
    unfold W
    rw [Pi.mul_apply, Pi.mul_apply, hf, hf,
      mul_mul_mul_comm, ← pow_add, ho.neg_one_pow, neg_one_mul]
  have hm := pair_moment hC ht hu hv hd hx' hy' hD h
  have hb := he (t+l) s (by omega) (by omega) hs.le (by omega) _ _
    (htest.smul (1/2)) (by positivity)
    ((Detect.Displacement.Report.Projection.skew_moment _ hw.bounded).trans hm)
  rw [Shell.mirror_smul, abs_of_pos (by norm_num : 0 < (1:ℝ)/2)] at hb
  exact (Detect.Displacement.Fold.mirror_update hν ht' hd hu hv hs hx hy).trans
    (by linarith only [hb])

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Terminal
end
