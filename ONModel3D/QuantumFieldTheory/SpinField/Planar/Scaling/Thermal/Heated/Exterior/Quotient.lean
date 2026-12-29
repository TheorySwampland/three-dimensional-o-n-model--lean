module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Entire
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Baire.Lemmas

/-! Compact heating from corrected critical coefficients. A common
coefficient limit determines the quotient on a dense set of doses
simultaneously for countably many support radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian PowerSeries QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Dose (source score value table)
open Exclusion.Wall (summable_at_dose value_limit)
open Equator.Rigid (factor)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {u v : ℕ → ℕ} {k M : ℕ} {Q : FieldLaw 2} {X : Config 2 (k+k)}

def insertion (ν : State) (S : LatticeFamily) (p : RealTest) (R : ℕ) (hr : 0 < R)
    (X : Config 2 (k+k)) (σ : SpinConfiguration 2) : ℝ :=
  factor ν S p R hr ^ k *
    XY.re (gridWord (Collision.cell (reciprocal R hr) ∘ X) (fun x => XY.point (σ x)))

theorem continuous_insertion (ν : State) (S : LatticeFamily) (p : RealTest)
    (R : ℕ) (hr : 0 < R) (X : Config 2 (k+k)) :
    Continuous (insertion ν S p R hr X) :=
  continuous_const.mul (XY.continuous_re.comp ((map_continuous _).comp
    (continuous_pi fun x => XY.point.continuous.comp (continuous_apply x))))

def Controlled (P : ℕ → PowerSeries ℝ) (a : ℕ → ℝ) : Prop :=
  (∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ i in atTop, ∀ n, ‖coeff n (P i)‖ ≤ Exclusion.majorant C c n) ∧
  ∀ n, Tendsto (fun i => coeff n (P i)) atTop (𝓝 (a n))

def total (a : ℕ → ℝ) (t : ℝ) := ∑' n, t ^ n * a n

variable {A B : ℕ → PowerSeries ℝ} {a b : ℕ → ℝ}

theorem Controlled.sum (h : Controlled A a) (t : ℝ) :
    (∀ᶠ i in atTop, Summable (Dose.term (A i) t)) ∧
    Tendsto (fun i => value (A i) t) atTop (𝓝 (total a t)) := by
  obtain ⟨⟨C,hC,c,hc,hb⟩,ha⟩ := h
  exact ⟨hb.mono (fun _ hi => summable_at_dose hC hc hi t),value_limit hC hc hb ha t⟩

theorem Controlled.analytic (h : Controlled A a) :
    AnalyticOnNhd ℝ (total a) Set.univ := by
  obtain ⟨⟨C,hC,c,hc,hb⟩,ha⟩ := h
  have hn (n : ℕ) : ‖coeff n (PowerSeries.mk a)‖ ≤ Exclusion.majorant C c n := by
    rw [coeff_mk]
    exact le_of_tendsto (ha n).norm (hb.mono fun _ hi => hi n)
  let F := FormalMultilinearSeries.ofScalars ℝ a
  have hr : F.radius = ⊤ := by
    apply F.radius_eq_top_of_summable_norm
    intro r
    refine (summable_at_dose hC hc hn (r : ℝ)).norm.congr fun n => ?_
    simp only [Dose.term,coeff_mk,norm_mul,norm_pow,F,FormalMultilinearSeries.ofScalars_norm,
      mul_comm]
    exact congrArg (fun s : ℝ => ‖a n‖ * s ^ n)
      (Real.norm_of_nonneg (show 0 ≤ (r:ℝ) from r.property)) |>.trans (mul_comm _ _)
  have hs : F.sum = total a := by
    funext t
    refine (FormalMultilinearSeries.ofScalars_sum_eq a t).trans (tsum_congr fun n => ?_)
    rw [smul_eq_mul,mul_comm]
  rw [← hs]
  simpa [hr] using F.analyticOnNhd

theorem Controlled.regular (h : Controlled A a) (h0 : ∀ᶠ i in atTop, constantCoeff (A i) = 1) :
    IsOpen {t | total a t ≠ 0} ∧ Dense {t | total a t ≠ 0} := by
  have han := h.analytic
  have hz : a 0 = 1 := by
    apply tendsto_nhds_unique (h.2 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [h0] with i hi
    rw [coeff_zero_eq_constantCoeff_apply,hi]
  have h1 : total a 0 = 1 := by simp [total,hz,zero_pow_eq]
  refine ⟨isOpen_ne_fun (continuous_iff_continuousAt.mpr fun t =>
    (han t (Set.mem_univ t)).continuousAt) continuous_const,dense_iff_inter_open.mpr ?_⟩
  rintro U ho ⟨x,hx⟩
  by_contra hn
  have he : total a =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hx] with t ht
    exact by_contradiction fun hne => hn ⟨t,ht,hne⟩
  have he' := han.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ x) he (Set.mem_univ 0)
  exact one_ne_zero (h1.symm.trans he')

def Expansion (ν : State) (S : LatticeFamily) (p : RealTest) (T : ℕ → ℝ)
    (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) (M : ℕ) (X : Config 2 (k+k))
    (a b : ℕ → ℝ) : Prop :=
  ∃ A : ℕ → PowerSeries ℝ, (∀ᶠ i in atTop, constantCoeff (A i) = 1) ∧
    Controlled (fun i => A i * source ν (score ν T (M+1) (u i))
      (insertion ν S p (u i) (hu i) X)) a ∧
    Controlled (fun i => A i * source ν (score ν T (M+1) (u i)) 1) b

variable {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i}

theorem Expansion.limit (h : Expansion ν S p T u hu M X a b) :
    IsOpen {t | total b t ≠ 0} ∧ Dense {t | total b t ≠ 0} ∧
    ∀ t, total b t ≠ 0 → Tendsto (fun i => compact ν S p T t M (u i) (hu i) X)
      atTop (𝓝 (total a t / total b t)) := by
  obtain ⟨A,hA,hn,hd⟩ := h
  obtain ⟨ho,hr⟩ := hd.regular (hA.mono fun i hi => by
    simp only [map_mul,hi,Dose.source_zero,Pi.one_apply,integral_const,probReal_univ,
      one_smul,mul_one])
  refine ⟨ho,hr,fun t ht => ?_⟩
  obtain ⟨hn',hn''⟩ := hn.sum t
  obtain ⟨hd',hd''⟩ := hd.sum t
  refine (hn''.div hd'' ht).congr' ?_
  filter_upwards [hn',hd',hd''.eventually_ne ht] with i hi hj hk
  rw [Pi.div_apply]
  rw [← Dose.quotient (Dose.continuous_score ν T (M+1) (u i))
    (continuous_insertion ν S p (u i) (hu i) X) hi hj hk]
  simp only [insertion,integral_const_mul]
  rfl

theorem common_doses
    (he : ∀ M, ∃ a b, Expansion ν S p T u hu M X a b ∧ Expansion ν S p T v hv M X a b) :
    Dense {t : ℝ | ∀ M, ∃ z : ℝ,
      Tendsto (fun i => compact ν S p T t M (u i) (hu i) X) atTop (𝓝 z) ∧
      Tendsto (fun i => compact ν S p T t M (v i) (hv i) X) atTop (𝓝 z)} := by
  choose f g hf hg using he
  have hr := fun M => (hf M).limit
  have hd := dense_iInter_of_isOpen (fun M => (hr M).1) (fun M => (hr M).2.1)
  refine hd.mono fun t ht M => ?_
  have h' := Set.mem_iInter.mp ht M
  exact ⟨_,(hr M).2.2 t h',(hg M).limit.2.2 t h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
