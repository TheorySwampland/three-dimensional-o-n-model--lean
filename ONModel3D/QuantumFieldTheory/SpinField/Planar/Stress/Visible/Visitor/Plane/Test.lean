module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Difference

/-!
# Finite reflected words approximating a local source

A single approximating functional works for every finite linear
combination on the positive side of the reflection plane.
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

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

structure Test (ρ : ℝ) where
  ι : Type
  [finite : Fintype ι]
  b : ι → PlaneWord ρ
  w : ι → ℝ

attribute [instance] Test.finite

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B ρ ε : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {F : Reading}

def Test.value (q : Test ρ) (K : Kernel 2) : Reading :=
  fun m l y => ∑ j, q.w j * K ((q.b j).length + m)
    (Fin.append (q.b j).label l) (Fin.append (planeMirror ρ ∘ (q.b j).point) y)

def Test.tensor (q : Test ρ) (K : Kernel 2) (Δ B : ℝ) : Moving :=
  fun m A l x y => ∑ j, q.w j * Visitor.pure K Δ B ((q.b j).length + m) A
    (Fin.append (q.b j).label l) x (Fin.append (planeMirror ρ ∘ (q.b j).point) y)

def Test.Close (q : Test ρ) (K : Kernel 2) (F : Reading) (ε : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] (a : α → PlaneWord ρ) (w : α → ℝ),
    |∑ i, w i * (F (a i).length (a i).label (a i).point -
      q.value K (a i).length (a i).label (a i).point)| ≤ ε * planeNorm K ρ a w

def Approximation (K : Kernel 2) (F : Reading) (q : ℝ → Test ρ) : Prop :=
  ∀ ε : ℝ, 0 < ε → (q ε).Close K F ε

theorem exists_test (hν : IsFreeBoundaryState betaChi ν)
    (hm : ∀ m, HasSpinKernelLimit ν z K m) (hf : Sphere.PlaneBound K p 0 F) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ q : ℝ → Test ρ, Approximation K F q := by
  obtain ⟨C,R,_,hR,hF⟩ := hf
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hR
  have he (ε : ℝ) : ∃ q : Test ρ, 0 < ε → q.Close K F ε := by
    by_cases hε : 0 < ε
    · obtain ⟨β,hβ,b,v,h⟩ := Sphere.plane_approximate hν hm hρ
        (F := fun a => F a.length a.label a.point) (hF ρ hρ hρ') hε
      exact ⟨⟨β,b,v⟩,fun _ => h⟩
    · exact ⟨⟨Empty,Empty.elim,Empty.elim⟩,fun h => (hε h).elim⟩
  choose q hq using he
  exact ⟨ρ,hρ,q,hq⟩

theorem source_tests (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ q : ℝ → Test ρ, Approximation K (reading G c) q := by
  have hm := spinKernelLimit_of_conformal hν hS h
  exact exists_test hν hm (Sphere.plane_zero hν hm (wall_of_twist hν ht) hn hd hG.presents
    (fun {_} l {_} hy => (hG.analytic_target l hy).continuousAt))

theorem Approximation.value {q : ℝ → Test ρ} (hq : Approximation K F q)
    (l : Fin m → Fin 2) (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0) :
    Tendsto (fun ε => (q ε).value K m l y) (𝓝[>] 0) (𝓝 (F m l y)) := by
  let d : Unit → PlaneWord ρ := fun _ => ⟨m,l,y,hy,ha⟩
  have hb : Tendsto (fun ε => ε * planeNorm K ρ d 1) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (planeNorm K ρ d 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.norm_eq_abs,abs_sub_comm]
  simpa [d] using hq ε hε d 1

open Compact.Active (append_analytic)

def Smooth (K : Kernel 2) : Prop :=
  ∀ m l y, Function.Injective y → AnalyticAt ℝ (K m l) y

def joined (a : PlaneWord ρ) (y : Config 2 m) : Config 2 (a.length+m) :=
  Fin.append (planeMirror ρ ∘ a.point) y

theorem joined_injective (a : PlaneWord ρ) (hy : Function.Injective y)
    (ha : ∀ i, ρ / 2 < y i 0) : Function.Injective (joined a y) :=
  Sphere.plane_distinct a ⟨m,0,y,hy,ha⟩

theorem joined_analytic (hk : Smooth K) (a : PlaneWord ρ) (l : Fin m → Fin 2)
    (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0) :
    AnalyticAt ℝ (fun z => K (a.length+m) (Fin.append a.label l) (joined a z)) y :=
  (hk _ _ _ (joined_injective a hy ha)).comp
    (f := fun z => joined a z) (append_analytic _ y)

theorem Test.analytic (q : Test ρ) (hk : Smooth K) (l : Fin m → Fin 2)
    (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0) :
    AnalyticAt ℝ (q.value K m l) y :=
  Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul (joined_analytic hk (q.b j) l hy ha)

theorem leg_sum {ι : Type} [Fintype ι] {H : ι → Config 2 m → ℝ}
    (hH : ∀ j, DifferentiableAt ℝ (H j) y) (w : ι → ℝ)
    (Δ : ℝ) (i : Fin m) (a : Fin 3) :
    legAction Δ (fun z => ∑ j, w j * H j z) y i a =
      ∑ j, w j * legAction Δ (H j) y i a := by
  have he : (fun z => ∑ j, w j * H j z) = fun z => ∑ j, (w j • H j) z := rfl
  have hd (j : ι) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ (w j • H j) y :=
    (hH j).const_smul _
  rw [he, legAction, fderiv_fun_sum hd]
  simp only [legAction, sum_apply, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Test.leg (q : Test ρ) (hk : Smooth K) (l : Fin m → Fin 2)
    (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0)
    (Δ : ℝ) (i : Fin m) (a : Fin 3) :
    legAction Δ (q.value K m l) y i a =
      ∑ j, q.w j * legAction Δ
        (K ((q.b j).length+m) (Fin.append (q.b j).label l))
        (joined (q.b j) y) (Fin.natAdd (q.b j).length i) a := by
  refine (leg_sum (fun j => (joined_analytic hk (q.b j) l hy ha).differentiableAt)
    q.w Δ i a).trans ?_
  refine Finset.sum_congr rfl fun j _ => congrArg (q.w j * ·) ?_
  exact prefix_leg (hk _ _ _ (joined_injective (q.b j) hy ha)) Δ i a

theorem Test.Close.slope {q : Test ρ} (hq : q.Close K F ε)
    (hk : Smooth K) (hε : 0 < ε) (l : Fin m → Fin 2)
    (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0)
    (hf : DifferentiableAt ℝ (F m l) y) (v : Config 2 m)
    {C : ℝ} (hc : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ hy' ha', planeNorm K ρ ![⟨m,l,y+t • v,hy',ha'⟩,⟨m,l,y,hy,ha⟩] ![t⁻¹,-t⁻¹] ≤ C) :
    |fderiv ℝ (F m l) y v - fderiv ℝ (q.value K m l) y v| ≤ ε * C := by
  have hv := ((hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.sub
    (((q.analytic hk l hy ha).differentiableAt.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right)).abs
  apply le_of_tendsto hv
  filter_upwards [hc] with t ht
  obtain ⟨hy',ha',ht⟩ := ht
  have hb := (hq ![⟨m,l,y+t • v,hy',ha'⟩,⟨m,l,y,hy,ha⟩] ![t⁻¹,-t⁻¹]).trans
    (mul_le_mul_of_nonneg_left ht hε.le)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
  refine le_trans (le_of_eq (congrArg abs ?_)) hb
  simp only [smul_eq_mul]
  ring

theorem Approximation.slope {q : ℝ → Test ρ} (hq : Approximation K F q)
    (hk : Smooth K) (hρ : 0 < ρ) (l : Fin m → Fin 2)
    (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0)
    (hf : DifferentiableAt ℝ (F m l) y) (v : Config 2 m) :
    Tendsto (fun ε => fderiv ℝ ((q ε).value K m l) y v) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (F m l) y v)) := by
  obtain ⟨C,_,hc⟩ := Sphere.plane_difference hk hρ l hy ha v
  have hb : Tendsto (fun ε => ε * C) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact Test.Close.slope (hq ε hε) hk hε l hy ha hf v hc

theorem Approximation.leg {q : ℝ → Test ρ} (hq : Approximation K F q)
    (hk : Smooth K) (hρ : 0 < ρ) (l : Fin m → Fin 2)
    (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0)
    (hf : DifferentiableAt ℝ (F m l) y) (Δ : ℝ) (i : Fin m) (a : Fin 3) :
    Tendsto (fun ε => legAction Δ ((q ε).value K m l) y i a) (𝓝[>] 0)
      (𝓝 (legAction Δ (F m l) y i a)) :=
  (hq.slope hk hρ l hy ha hf _).add ((hq.value l hy ha).const_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
