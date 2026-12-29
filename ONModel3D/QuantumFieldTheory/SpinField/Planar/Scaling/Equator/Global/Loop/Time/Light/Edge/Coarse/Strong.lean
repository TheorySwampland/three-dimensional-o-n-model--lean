module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse

open Filter MeasureTheory
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure Config}

theorem restrict_le (p : Index) (x : Plane.Whole ν) :
    ‖Plane.restrict ν p x‖ ≤ ‖x‖ :=
  ((Plane.restrict ν p).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Plane.restrict_bound ν p))

theorem restrict_norm_limit (hν : IsFreeBoundaryState betaChi ν) (l : Filter ℕ)
    (x : Plane.Whole ν) : Tendsto (fun p => ‖Plane.restrict ν p x‖) (mesh l) (𝓝 ‖x‖) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (Plane.return_limit hν l x).norm tendsto_const_nhds (fun p => ?_) (fun p => restrict_le p x)
  exact ((Plane.restrict ν p).adjoint.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Plane.back_bound ν p))

set_option maxHeartbeats 1800000 in
/-- A wave section admitting common approximants at every positive tolerance
has a single realizing vector on the entire plane. -/
theorem of_approx (hν : IsFreeBoundaryState betaChi ν) (v : ∀ p, Wave.Layer p)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y : Plane.Whole ν, ∀ l : Filter ℕ,
      ∀ᶠ p in mesh l, ‖v p - Plane.restrict ν p y‖ < ε) :
    ∃ y : Plane.Whole ν, ∀ l : Filter ℕ,
      Tendsto (fun p => ‖v p - Plane.restrict ν p y‖) (mesh l) (𝓝 0) := by
  let e (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose y hy using fun n => h (e n) (by dsimp [e]; positivity)
  have hd (n m : ℕ) : dist (y n) (y m) ≤ e n + e m := by
    rw [dist_eq_norm]
    apply le_of_tendsto (restrict_norm_limit hν atTop _)
    filter_upwards [hy n atTop,hy m atTop] with p hp hq
    rw [map_sub]
    rw [norm_sub_rev] at hp
    exact ((norm_sub_le_norm_sub_add_norm_sub _ (v p) _).trans_lt (add_lt_add hp hq)).le
  have hc : CauchySeq y := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he.eventually_lt_const (half_pos hε))
    exact ⟨N,fun n hn m hm => (hd n m).trans_lt
      ((add_lt_add (hN n hn) (hN m hm)).trans_eq (add_halves ε))⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,fun l => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hpos := half_pos hε
  obtain ⟨n,hn,hn'⟩ := ((he.eventually_lt_const hpos).and
    (Metric.tendsto_nhds.mp hx _ hpos)).exists
  filter_upwards [hy n l] with p hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  have hs : ‖Plane.restrict ν p (y n) - Plane.restrict ν p x‖ < ε / 2 := by
    rw [← map_sub]
    exact (restrict_le p _).trans_lt (by simpa only [dist_eq_norm] using hn')
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Plane.restrict ν p (y n)) _).trans_lt
    ((add_lt_add (hp.trans hn) hs).trans_eq (add_halves ε))

private def compatible (A : ∀ p : Index, Wave.Layer p →L[ℂ] Wave.Layer p)
    (x y : Plane.Whole ν) : Prop :=
  ∀ l : Filter ℕ, Tendsto (fun p => ‖A p (Plane.restrict ν p x) - Plane.restrict ν p y‖)
    (mesh l) (𝓝 0)

private theorem compatible_add {A : ∀ p, Wave.Layer p →L[ℂ] Wave.Layer p}
    {x x' y y' : Plane.Whole ν} (h : compatible A x y) (h' : compatible A x' y') :
    compatible A (x+x') (y+y') := by
  intro l
  have ht := (h l).add (h' l)
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) ht
  simp only [map_add,add_sub_add_comm]
  exact norm_add_le _ _

private theorem compatible_smul {A : ∀ p, Wave.Layer p →L[ℂ] Wave.Layer p}
    {x y : Plane.Whole ν} (h : compatible A x y) (a : ℂ) : compatible A (a • x) (a • y) := by
  intro l
  simpa only [map_smul,← smul_sub,norm_smul,mul_zero] using (h l).const_mul ‖a‖

set_option maxHeartbeats 1800000 in
private theorem compatible_unique (hν : IsFreeBoundaryState betaChi ν)
    {A : ∀ p, Wave.Layer p →L[ℂ] Wave.Layer p}
    {x y z : Plane.Whole ν} (hy : compatible A x y) (hz : compatible A x z) : y = z := by
  have hsum := (hy atTop).add (hz atTop)
  rw [zero_add] at hsum
  have h := (le_of_tendsto_of_tendsto (restrict_norm_limit hν atTop (y-z)) hsum
    (.of_forall fun p => by
      change ‖Plane.restrict ν p (y-z)‖ ≤
        ‖A p (Plane.restrict ν p x)-Plane.restrict ν p y‖ +
          ‖A p (Plane.restrict ν p x)-Plane.restrict ν p z‖
      rw [map_sub]
      rw [norm_sub_rev (A p (Plane.restrict ν p x)) (Plane.restrict ν p y)]
      exact norm_sub_le_norm_sub_add_norm_sub (Plane.restrict ν p y)
        (A p (Plane.restrict ν p x)) (Plane.restrict ν p z)))
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

private def source (A : ∀ p : Index, Wave.Layer p →L[ℂ] Wave.Layer p) :
    Submodule ℂ (Plane.Whole ν) where
  carrier := {x | ∃ y, compatible A x y}
  zero_mem' := ⟨0,fun l => by
    simpa only [map_zero,sub_zero,norm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : Index => (0 : ℝ)) (mesh l) (𝓝 0))⟩
  add_mem' := fun ⟨_,hy⟩ ⟨_,hz⟩ => ⟨_,compatible_add hy hz⟩
  smul_mem' := fun a _ ⟨_,hy⟩ => ⟨_,compatible_smul hy a⟩

private theorem wave_bound {A : ∀ p : Index, Wave.Layer p →L[ℂ] Wave.Layer p} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ p, ‖A p‖ ≤ C) (p : Index) (x : Plane.Whole ν) :
    ‖A p (Plane.restrict ν p x)‖ ≤ C * ‖x‖ :=
  ((A p).le_opNorm _).trans (mul_le_mul (hA p) (restrict_le p x) (norm_nonneg _) hC)

set_option maxHeartbeats 1000000 in
private theorem source_complete (hν : IsFreeBoundaryState betaChi ν)
    {A : ∀ p : Index, Wave.Layer p →L[ℂ] Wave.Layer p} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ p, ‖A p‖ ≤ C) (K : Submodule ℂ (Plane.Whole ν)) (hK : K ≤ source (ν := ν) A)
    (x : Plane.Whole ν) (hx : x ∈ closure (K : Set (Plane.Whole ν))) :
    ∃ y, compatible A x y := by
  show ∃ y : Plane.Whole ν, ∀ l : Filter ℕ,
    Tendsto (fun p => ‖A p (Plane.restrict ν p x) - Plane.restrict ν p y‖) (mesh l) (𝓝 0)
  refine of_approx hν (fun p => A p (Plane.restrict ν p x)) ?_
  intro ε hε
  have hpos : 0 < 2*(C+1) := by linarith only [hC]
  obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp hx (ε/(2*(C+1))) (div_pos hε hpos)
  have hzK : z ∈ source (ν := ν) A := hK hz
  obtain ⟨y,hy⟩ : ∃ y, compatible A z y := hzK
  refine ⟨y,fun l => ?_⟩
  filter_upwards [(hy l).eventually_lt_const (half_pos hε)] with p hp
  have hz' : C * ‖x-z‖ < ε/2 := by
    rw [dist_eq_norm] at hxz
    have hh := (lt_div_iff₀ hpos).mp hxz
    rw [mul_comm] at hh
    nlinarith only [hh,norm_nonneg (x-z)]
  have hb : ‖A p (Plane.restrict ν p x) - A p (Plane.restrict ν p z)‖ ≤ C * ‖x-z‖ := by
    rw [← map_sub,← map_sub]
    exact wave_bound hC hA p (x-z)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A p (Plane.restrict ν p z)) _).trans_lt
    ((add_lt_add (hb.trans_lt hz') hp).trans_eq (add_halves ε))

set_option maxHeartbeats 900000 in
private theorem compatible_bound (hν : IsFreeBoundaryState betaChi ν)
    {A : ∀ p : Index, Wave.Layer p →L[ℂ] Wave.Layer p} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ p, ‖A p‖ ≤ C) {x y : Plane.Whole ν}
    (h : compatible A x y) : ‖y‖ ≤ C * ‖x‖ := by
  have hs := (h atTop).add (tendsto_const_nhds (x := C * ‖x‖))
  rw [zero_add] at hs
  apply le_of_tendsto_of_tendsto (restrict_norm_limit hν atTop y) hs
  refine .of_forall fun p => ?_
  change ‖Plane.restrict ν p y‖ ≤
    ‖A p (Plane.restrict ν p x) - Plane.restrict ν p y‖ + C * ‖x‖
  rw [norm_sub_rev]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl (wave_bound hC hA p x))

set_option maxHeartbeats 900000 in
/-- A bounded family with strong outputs on a total family determines a unique
bounded full-plane action, with the same operator norm bound. -/
theorem linear_of_total (hν : IsFreeBoundaryState betaChi ν)
    (A : ∀ p : Index, Wave.Layer p →L[ℂ] Wave.Layer p) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ p, ‖A p‖ ≤ C)
    (D : Set (Plane.Whole ν)) (hD : (Submodule.span ℂ D).topologicalClosure = ⊤)
    (h : ∀ x ∈ D, ∃ y, ∀ l : Filter ℕ,
      Tendsto (fun p => ‖A p (Plane.restrict ν p x) - Plane.restrict ν p y‖) (mesh l) (𝓝 0)) :
    ∃ T : Plane.Whole ν →L[ℂ] Plane.Whole ν, ‖T‖ ≤ C ∧
      ∀ (l : Filter ℕ) (x : Plane.Whole ν),
        Tendsto (fun p => ‖A p (Plane.restrict ν p x) - Plane.restrict ν p (T x)‖)
          (mesh l) (𝓝 0) := by
  let K : Submodule ℂ (Plane.Whole ν) := Submodule.span ℂ D
  have hK : K ≤ source (ν := ν) A := Submodule.span_le.mpr h
  have hall (x : Plane.Whole ν) : ∃ y, compatible A x y := by
    refine source_complete hν hC hA K hK x ?_
    change x ∈ (Submodule.span ℂ D).topologicalClosure
    rw [hD]
    exact Submodule.mem_top
  choose T hT using hall
  let S : Plane.Whole ν →ₗ[ℂ] Plane.Whole ν :=
    { toFun := T
      map_add' := fun x y => compatible_unique hν (hT (x+y)) (compatible_add (hT x) (hT y))
      map_smul' := fun c x => compatible_unique hν (hT (c • x)) (compatible_smul (hT x) c) }
  have hbound (x : Plane.Whole ν) : ‖S x‖ ≤ C * ‖x‖ :=
    compatible_bound hν hC hA (hT x)
  let B := S.mkContinuous C hbound
  exact ⟨B,B.opNorm_le_bound hC hbound,fun l x => hT x l⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse
end
