module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.ReadRisk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Reread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Sample
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! The prediction difference at each physical site is the sum of the
two component gains, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Fisher

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Construction.Posterior.Precision (risk compact_bound)
open LayerBridge.Exterior (read continuous_read)

variable {U J P : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {ν : Channel.State} (X : ℝ) {K : Type} [Fintype K]

theorem read_integral {f : Sample → ℝ} (hν : ResamplesWindow β U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hf : Measurable f) (ho : On (J ∪ P) D A f) (hi : Integrable f (Magnetic.law ν X A)) :
    Integrable (fun p => ∫ e, f (fill P (p,e)) ∂Budget.Trial.Magnetic.reading β ν X U J D A p P)
      (Magnetic.law ν X A) ∧
      (∫ p, ∫ e, f (fill P (p,e)) ∂Budget.Trial.Magnetic.reading β ν X U J D A p P
        ∂Magnetic.law ν X A) = ∫ p, f p ∂Magnetic.law ν X A := by
  have hU : On U D A f :=
    fun p q hs => ho p q (fun i hi => hs i (union_subset hj hp hi))
  have he (p : Sample) : (∫ e, f (fill P (p,e)) ∂Budget.Trial.Magnetic.reading β ν X U J D A p P) =
      ∫ σ, f (replaceState (p,σ)) ∂(Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure := by
    have hm : Measurable (fun e => f (fill P (p,e))) :=
      hf.comp ((measurable_fill P).comp measurable_prodMk_left)
    have hw : Measurable (fun σ => f (replaceState (p,σ))) :=
      hf.comp (measurable_replaceState.comp measurable_prodMk_left)
    have ht : Measurable (fun σ : Channel.Field => f (fill P (p,LayerBridge.Exterior.read P σ))) :=
      hm.comp (LayerBridge.Exterior.continuous_read P).measurable
    rw [Budget.Trial.Magnetic.reading, integral_map (LayerBridge.Exterior.continuous_read P).measurable.aemeasurable
      hm.aestronglyMeasurable]
    change (∫ σ, f (fill P (p,LayerBridge.Exterior.read P σ)) ∂(Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure) = _
    rw [Budget.Trial.Magnetic.integral_state _ _ _ _ _ _ _ ht,Budget.Trial.Magnetic.integral_state _ _ _ _ _ _ _ hw]
    refine integral_congr_ae (ae_of_all _ fun η =>
      congrArg (Budget.Trial.Magnetic.posterior β ν X U J D A p η * ·) ?_)
    refine ho _ _ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    intro i hi
    by_cases h : i ∈ P
    · simp [fill,White.fill,fillRegion,LayerBridge.Exterior.read,replaceState,h]
    have hj' := (mem_union.mp hi).resolve_right h
    simp [fill,White.fill,fillRegion,replaceState,h,hj']
  simp_rw [he]
  exact sample_integral X hν hj hd ha hf hU hi

theorem more_integral (hν : ResamplesWindow β U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {Y : K → Channel.Field → ℝ} (hy : ∀ j, Continuous (Y j))
    (hl : ∀ j, DependsOn (Y j) (U : Set Site)) (u v : K → ℝ) (t : ℝ) (i : K) :
    Integrable (fun p => more β ν X U J P D A Y u v p t i) (Magnetic.law ν X A) ∧
    (∫ p, more β ν X U J P D A Y u v p t i ∂Magnetic.law ν X A) =
      (∫ p, Stress.Fixed.Construction.Posterior.Precision.risk (Budget.Trial.Magnetic.state β ν X U J D A p) (curve Y u v t) (Y i) ∂Magnetic.law ν X A) -
      (∫ p, Stress.Fixed.Construction.Posterior.Precision.risk (Budget.Trial.Magnetic.state β ν X U (J ∪ P) D A p) (curve Y u v t) (Y i)
        ∂Magnetic.law ν X A) := by
  let F := fun J p => Stress.Fixed.Construction.Posterior.Precision.risk (Budget.Trial.Magnetic.state β ν X U J D A p) (curve Y u v t) (Y i)
  have hs (j : K) : Continuous (curve Y u v t j) := continuous_const.mul (hy j)
  have hu (j : K) : DependsOn (curve Y u v t j) (U : Set Site) :=
    fun _ _ h => congrArg (_ * ·) (hl j h)
  have hm (J : Finset Site) : Measurable (F J) :=
    measurable_risk (Budget.Trial.Magnetic.state β ν X U J D A) (Budget.Trial.Magnetic.state_measurable ..)
      (W := fun _ => curve Y u v t)
      (fun j => (hs j).measurable.comp measurable_snd) (hy i).measurable
  have hi (J : Finset Site) : Integrable (F J) (Magnetic.law ν X A) := by
    obtain ⟨B,hB⟩ := Stress.Fixed.Construction.Posterior.Precision.compact_bound (hy i)
    exact Integrable.of_bound (hm J).aestronglyMeasurable (2*(B*B))
      (ae_of_all _ fun _ => risk_bound _ hB hs)
  have ho := risk_on (β := β) ν X (J ∪ P) hd ha (fun j => (hs j).measurable) hu
    (hy i).measurable (hl i)
  obtain ⟨h₁,h₂⟩ := read_integral X hν hj hp hd ha (hm _) ho (hi _)
  simp_rw [more_risk ν X J hp D A hy]
  exact ⟨(hi J).sub h₁, (integral_sub (hi J) h₁).trans
    (congrArg ((∫ p, F J p ∂Magnetic.law ν X A) - ·) h₂)⟩

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Budget.Trial Budget.Trial.Magnetic

open scoped ENNReal

variable {U J P W V : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {ν : Channel.State} {X : ℝ} {Z : (↥W × Fin 2) → Channel.Field → ℝ}

variable (β) in
def reply (ν : Channel.State) (X : ℝ) (U J P : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (Z : (↥W × Fin 2) → Channel.Field → ℝ)
    (u v : (↥W × Fin 2) → ℝ) (t : ℝ) (x : Site) : ℝ :=
  if hx : x ∈ W then ∑ i : Fin 2, ∫ p, more β ν X U J P D A Z u v p t (⟨x,hx⟩,i)
    ∂Magnetic.law ν X A else 0

theorem reply_nonneg (ν : Channel.State) (X : ℝ) (U J P : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (Z : (↥W × Fin 2) → Channel.Field → ℝ)
    (u v : (↥W × Fin 2) → ℝ) (t : ℝ) (x : Site) :
    0 ≤ reply β ν X U J P D A Z u v t x := by
  unfold reply
  split
  · exact sum_nonneg fun _ _ => integral_nonneg fun _ => more_nonneg ..
  exact le_rfl

theorem measurable_reply (ν : Channel.State) (X : ℝ) (J : Finset Site) (hp : P ⊆ U)
    (D : Finset White.Tag) (A : Finset Tag) (hz : ∀ j, Continuous (Z j))
    (u v : (↥W × Fin 2) → ℝ) (x : Site) :
    Measurable (fun t => reply β ν X U J P D A Z u v t x) := by
  by_cases hx : x ∈ W
  · simp only [reply,dite_eq_left hx]
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_more ν X J hp D A hz u v (⟨x,hx⟩,i)).stronglyMeasurable.integral_prod_right'
        (ν := Magnetic.law ν X A)).measurable
  simp only [reply,dite_eq_right hx]
  exact measurable_const

theorem reply_sum (X : ℝ) (hν : ResamplesWindow β U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hz : ∀ j, Continuous (Z j)) (hl : ∀ j, DependsOn (Z j) (U : Set Site))
    (u v : (↥W × Fin 2) → ℝ) (hv : V ⊆ W) (t : ℝ) :
    ENNReal.ofReal (∑ x ∈ V, reply β ν X U J P D A Z u v t x) =
      ∫⁻ p, ENNReal.ofReal (∑ z, marker V z * more β ν X U J P D A Z u v p t z)
        ∂Magnetic.law ν X A := by
  let R := fun z p => more β ν X U J P D A Z u v p t z
  have hi (z : ↥W × Fin 2) : Integrable (fun p => marker V z * R z p) (Magnetic.law ν X A) :=
    (more_integral X hν hj hp hd ha hz hl u v t z).1.const_mul _
  have hs : W.filter (· ∈ V) = V := by
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨hv h,h⟩⟩
  have hn (p : Sample) : 0 ≤ ∑ z, marker V z * R z p := by
    refine sum_nonneg fun z _ => mul_nonneg ?_ (more_nonneg ..)
    unfold marker
    split <;> simp
  have he : (∑ x ∈ V, reply β ν X U J P D A Z u v t x) =
      ∑ x ∈ W, if x ∈ V then reply β ν X U J P D A Z u v t x else 0 := by
    rw [← sum_filter,hs]
  have hi' : Integrable (fun p => ∑ z, marker V z * R z p) (Magnetic.law ν X A) :=
    integrable_finsetSum _ fun z _ => hi z
  change _ = ∫⁻ p, ENNReal.ofReal (∑ z, marker V z * R z p) ∂Magnetic.law ν X A
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn)]
  refine congrArg ENNReal.ofReal ?_
  rw [integral_finsetSum _ (fun z _ => hi z),Fintype.sum_prod_type,he,← sum_attach W,attach_eq_univ]
  apply sum_congr rfl
  intro x _
  by_cases hx : x.val ∈ V
  · simp only [reply,dite_eq_left x.property,marker,hx,ite_true,one_mul,R]
  simp only [marker,hx,ite_false,zero_mul,integral_zero,sum_const_zero]

theorem reply_budget (X : ℝ) (hν : ResamplesWindow β U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hz : ∀ j, Continuous (Z j)) (hl : ∀ j, DependsOn (Z j) (U : Set Site))
    (u v : (↥W × Fin 2) → ℝ) (hv : V ⊆ W) {K : ℝ} (hk : 0 ≤ K)
    (hb : (∫⁻ t in Set.Icc (0:ℝ) 1, ∫⁻ p,
      ENNReal.ofReal (∑ z, marker V z * more β ν X U J P D A Z u v p t z)
        ∂Magnetic.law ν X A) ≤ ENNReal.ofReal K) :
    (∀ x ∈ V, IntegrableOn (fun t => reply β ν X U J P D A Z u v t x) (Set.Icc (0:ℝ) 1)) ∧
    ∑ x ∈ V, (∫ t in Set.Icc (0:ℝ) 1, reply β ν X U J P D A Z u v t x) ≤ K := by
  let G := fun x t => reply β ν X U J P D A Z u v t x
  let S := fun t => ∑ x ∈ V, G x t
  have hm (x : Site) : Measurable (G x) := measurable_reply ν X J hp D A hz u v x
  have hn (x : Site) (t : ℝ) : 0 ≤ G x t := reply_nonneg ..
  have hs : Measurable S := Finset.measurable_fun_sum _ fun x _ => hm x
  have h₀ : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1), 0 ≤ S t :=
    ae_of_all _ fun t => sum_nonneg fun x _ => hn x t
  have h₁ : (∫⁻ t in Set.Icc (0:ℝ) 1, ENNReal.ofReal (S t)) ≤ ENNReal.ofReal K :=
    (lintegral_congr (fun t => reply_sum X hν hj hp hd ha hz hl u v hv t)).le.trans hb
  have hi : Integrable S (volume.restrict (Set.Icc (0:ℝ) 1)) :=
    ⟨hs.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h₀).mpr
      (lt_of_le_of_lt h₁ ENNReal.ofReal_lt_top)⟩
  have hg (x : Site) (hx : x ∈ V) :
      Integrable (G x) (volume.restrict (Set.Icc (0:ℝ) 1)) := by
    refine hi.mono' (hm x).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (hn x t)]
    exact single_le_sum (f := fun y => G y t) (fun y _ => hn y t) hx
  refine ⟨hg,?_⟩
  change ∑ x ∈ V, (∫ t in Set.Icc (0:ℝ) 1, G x t) ≤ K
  rw [← integral_finsetSum _ hg]
  exact (ENNReal.ofReal_le_ofReal_iff hk).mp
    ((ofReal_integral_eq_lintegral_ofReal hi h₀).le.trans h₁)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher
end
