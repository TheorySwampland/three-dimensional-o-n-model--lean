module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Shift

/-!
# Analytic motion of the small-ball flux

After translating back to the original cutoff, the derivatives of
that cutoff are fixed continuous weights. The moving insertion is
expanded in symmetric matrix units before integrating.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Insertion (pair pair_symm)

variable {m : ℕ} {x v : Point 2} {y : Config 2 m} {g : RealTest} {T : Moving}

theorem moved_traction (g : RealTest) (a : Fin 3) (x v : Point 2) :
    traction (move v g) a (x+v) =
      ∑ k : Fin 3 × Fin 3, (wardPartial ℝ k.1 g x * WardFlux.specialField (x+v) a k.2 / 2)
        • pair k := by
  ext i j
  simp only [traction, Matrix.of_apply, move_partial, pair, smul_add,
    Matrix.smul_single, smul_eq_mul, mul_one, Finset.sum_add_distrib,
    Matrix.add_apply, Matrix.sum_apply, Matrix.single_apply, Fintype.sum_prod_type]
  simp [ite_and]
  ring

theorem Regular.moved (h : Regular T) (l : Fin m → Fin 2)
    (a : Fin 3) (g : RealTest)
    (hi : Function.Injective (withCenter (Fin.cons (x+v) y))) :
    T m (traction (move v g) a (x+v)) l (x+v) y =
      ∑ k : Fin 3 × Fin 3, wardPartial ℝ k.1 g x *
        (WardFlux.specialField (x+v) a k.2 / 2 * T m (pair k) l (x+v) y) := by
  obtain ⟨L,hL⟩ := h.linear l (x+v) y hi
  rw [hL _ (traction_symm ..), moved_traction, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, hL _ (pair_symm _)]
  ring

theorem moved_zero (a : Fin 3) (v : Point 2) (hx : x ∉ rim g) :
    traction (move v g) a (x+v) = 0 := by
  have hz : fderiv ℝ g x = 0 := image_eq_zero_of_notMem_tsupport hx
  ext i j
  simp only [traction, Matrix.of_apply, move_partial]
  simp [wardPartial_apply, hz]

theorem special_analytic (a j : Fin 3) (x : Point 2) :
    AnalyticAt ℝ (fun z => WardFlux.specialField z a j) x := by
  simp only [WardFlux.specialField, Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Geometry.radius_sq,dotProduct]
  have hm (i : Fin 3) : AnalyticAt ℝ (fun z : Point 2 => z i) x :=
    (ContinuousLinearMap.proj i : Point 2 →L[ℝ] ℝ).analyticAt x
  exact ((analyticAt_const.mul (hm a)).mul (hm j)).sub
    ((Finset.analyticAt_fun_sum _ (fun i _ => (hm i).mul (hm i))).mul analyticAt_const)

theorem shift_analytic (y : Config 2 m) (v : Point 2) :
    AnalyticAt ℝ (fun a => shift a y) v := by
  refine (analyticAt_pi_iff (f := fun i (z : Point 2) => y i + z)).mpr fun _ => ?_
  exact analyticAt_const.add analyticAt_id

theorem Regular.localFlux_integral (h : Regular T) (l : Fin m → Fin 2)
    (a : Fin 3) (hg : IsCompact (rim g))
    (hi : ∀ x ∈ rim g, Function.Injective (withCenter (Fin.cons (x+v) y))) :
    localFlux T l y (move v g) a =
      ∑ k : Fin 3 × Fin 3, ∫ x in rim g, wardPartial ℝ k.1 g x *
        (WardFlux.specialField (x+v) a k.2 / 2 * T m (pair k) l (x+v) y) := by
  unfold localFlux
  rw [← integral_add_right_eq_self _ v,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := rim g)
      (fun x hx => by rw [moved_zero a v hx,h.zero])]
  rw [← integral_finsetSum]
  · exact setIntegral_congr_fun hg.measurableSet fun x hx => h.moved l a g (hi x hx)
  · intro k _
    apply ContinuousOn.integrableOn_compact hg
    refine (wardPartial ℝ k.1 g).continuous.continuousOn.mul
      (ContinuousOn.mul (ContinuousOn.div_const ?_ _) ?_)
    · intro x _
      exact ((special_analytic a k.2 (x+v)).continuousAt.comp
        (f := fun z => z+v) (by fun_prop)).continuousWithinAt
    · intro x hx
      exact ((h.analytic l _ (pair_symm k) _ _ (hi x hx)).continuousAt.comp
        (f := fun z => (z+v,y)) (by fun_prop)).continuousWithinAt

theorem Regular.flux_analytic (h : Regular T) (l : Fin m → Fin 2)
    (a : Fin 3) (hg : IsCompact (rim g))
    (hi : ∀ᶠ w in 𝓝 v, ∀ x ∈ rim g,
      Function.Injective (withCenter (Fin.cons (x + w) (shift w y)))) :
    AnalyticAt ℝ (fun w => localFlux T l (shift w y) (move w g) a) v := by
  let H (k : Fin 3 × Fin 3) (z : Point 2 × Point 2) :=
    WardFlux.specialField (z.2+z.1) a k.2 / 2 *
      T m (pair k) l (z.2+z.1) (shift z.1 y)
  have ha (k : Fin 3 × Fin 3) (x) (hx : x ∈ rim g) : AnalyticAt ℝ (H k) (v,x) := by
    have h₁ : AnalyticAt ℝ (fun z : Point 2 × Point 2 => z.2+z.1) (v,x) :=
      ((ContinuousLinearMap.snd ℝ (Point 2) (Point 2)).analyticAt _).add
        ((ContinuousLinearMap.fst ℝ (Point 2) (Point 2)).analyticAt _)
    have h₂ : AnalyticAt ℝ (fun z : Point 2 × Point 2 => shift z.1 y) (v,x) :=
      (shift_analytic y v).comp (f := Prod.fst) (x := (v,x))
        ((ContinuousLinearMap.fst ℝ (Point 2) (Point 2)).analyticAt (v,x))
    have h₃ := h.analytic l _ (pair_symm k) _ _ (hi.self_of_nhds x hx)
    exact (((special_analytic a k.2 (x+v)).comp
      (f := fun z : Point 2 × Point 2 => z.2+z.1) h₁).div_const).mul
      (h₃.comp (f := fun z : Point 2 × Point 2 => (z.2+z.1,shift z.1 y)) (h₁.prod h₂))
  have hr := Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun k _ => analytic_integral_compact (μ := volume) hg (ha k)
      (wardPartial ℝ k.1 g).continuous)
  apply hr.congr
  filter_upwards [hi] with w hw
  exact (h.localFlux_integral l a hg hw).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
