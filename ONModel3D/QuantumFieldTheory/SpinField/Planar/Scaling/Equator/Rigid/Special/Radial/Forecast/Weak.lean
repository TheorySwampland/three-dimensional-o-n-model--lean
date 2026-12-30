module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Functional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A plane prediction defines a bounded linear functional on
the full complex Hilbert space considered over the reals. Uniform
bounds extend pointwise convergence from a dense set of tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open Filter Set MeasureTheory
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced borel Local distance)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Equator.Peak.Wall.Width (Reading)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {N r q : ℕ → ℕ} {X Y : ℕ → Observable} {a b s t D M : ℝ}
    {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E →ₗᵢ[ℝ] H} {p : ℝ → H →L[ℂ] H} {x y : H}

open scoped Classical

def atPlane (C : Frame P (u : Filter ℕ)) (N : ℕ → ℕ) (j : P.E →ₗᵢ[ℝ] H)
    (t : ℝ) (X : ℕ → Observable) : H →L[ℝ] ℝ :=
  if h : ∃ y, Reading C N j X t y then
    Complex.reCLM.comp ((innerSL ℂ h.choose).restrictScalars ℝ)
  else 0

theorem atPlane_apply (hn : Tendsto N u atTop) (ht : 0 < t) (hy : Reading C N j X t y)
    (x : H) : atPlane C N j t X x = (⟪y,x⟫_ℂ).re := by
  let h : ∃ z, Reading C N j X t z := ⟨y,hy⟩
  rw [atPlane,dite_eq_left h,h.choose_spec.unique hy hn ht]
  rfl

theorem atPlane_norm (hn : Tendsto N u atTop) (ht : 0 < t) (hy : Reading C N j X t y) :
    ‖atPlane C N j t X‖ ≤ ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [atPlane_apply hn ht hy,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

variable {ι : Type*} {f : Filter ι} {L : ι → H →L[ℝ] ℝ} {S : Set H}

def Reads (f : Filter ι) (L : ι → H →L[ℝ] ℝ) (T : H →L[ℝ] ℝ) : Prop :=
  ∀ x, Tendsto (fun i => L i x) f (𝓝 (T x))

def weak (f : Filter ι) (L : ι → H →L[ℝ] ℝ) : H →L[ℝ] ℝ :=
  if h : ∃ T, Reads f L T then h.choose else 0

theorem Reads.unique [f.NeBot] {T : H →L[ℝ] ℝ} (h : Reads f L T) : weak f L = T := by
  let hx : ∃ Y, Reads f L Y := ⟨T,h⟩
  rw [weak,dite_eq_left hx]
  exact ContinuousLinearMap.ext fun v => tendsto_nhds_unique (hx.choose_spec v) (h v)

theorem Reads.norm [f.NeBot] {T : H →L[ℝ] ℝ} (h : Reads f L T)
    (hM : 0 ≤ M) (hL : ∀ᶠ i in f, ‖L i‖ ≤ M) : ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => le_of_tendsto (h x).norm ?_
  exact hL.mono fun i hi => (L i).le_of_opNorm_le hi x

private theorem weak_exists [f.NeBot] (hM : 0 ≤ M) (hL : ∀ᶠ i in f, ‖L i‖ ≤ M)
    (hd : Dense S) (ht : ∀ x ∈ S, ∃ a, Tendsto (fun i => L i x) f (𝓝 a)) (x : H) :
    ∃ a, Tendsto (fun i => L i x) f (𝓝 a) := by
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩)
  obtain ⟨y,hy,hs⟩ := Metric.dense_iff.mp hd x (ε/4/(M+1)) (by positivity)
  rw [Metric.mem_ball,dist_comm] at hy
  obtain ⟨a,ha⟩ := ht y hs
  have h : ∀ᶠ i in f, dist (L i x) a < ε/2 := by
    filter_upwards [hL,Metric.tendsto_nhds.mp ha (ε/4) (by positivity)] with i hi ht
    have hb : dist (L i x) (L i y) ≤ M*dist x y := by
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact (L i).le_of_opNorm_le hi _
    have hp := (lt_div_iff₀ (by positivity : 0 < M+1)).mp hy
    nlinarith only [hp,hb,ht,show 0 ≤ dist x y from dist_nonneg,dist_triangle (L i x) (L i y) a]
  refine ⟨Metric.ball a (ε/2),h,fun i hi k hk => ?_⟩
  rw [Metric.mem_ball] at hi hk
  exact (dist_triangle_right i k a).trans_lt ((add_lt_add hi hk).trans_eq (add_halves ε))

theorem weak_of_dense [f.NeBot] (hM : 0 ≤ M) (hL : ∀ᶠ i in f, ‖L i‖ ≤ M)
    (hd : Dense S) (ht : ∀ x ∈ S, ∃ a, Tendsto (fun i => L i x) f (𝓝 a)) :
    Reads f L (weak f L) := by
  choose T hT using weak_exists hM hL hd ht
  let T₀ : H →ₗ[ℝ] ℝ :=
    { toFun := T
      map_add' := fun x y => tendsto_nhds_unique (hT (x+y))
        (((hT x).add (hT y)).congr fun i => (map_add (L i) x y).symm)
      map_smul' := fun c x => tendsto_nhds_unique (hT (c • x))
        (((hT x).const_smul c).congr fun i => (map_smul (L i) c x).symm) }
  have hb (x : H) : ‖T₀ x‖ ≤ M*‖x‖ :=
    le_of_tendsto (hT x).norm (hL.mono fun i hi => (L i).le_of_opNorm_le hi _)
  have hv : Reads f L (T₀.mkContinuous M hb) := hT
  rwa [hv.unique]

variable {Z : Type*} [TopologicalSpace Z] {z : Z} {R : Z → ι → H →L[ℝ] ℝ}

theorem joint_of_dense [f.NeBot] (hM : 0 ≤ M)
    (hL : ∀ᶠ q in 𝓝 z ×ˢ f, ‖R q.1 q.2‖ ≤ M)
    (hd : Dense S) (ht : ∀ x ∈ S, ∃ a, Tendsto (fun q : Z × ι => R q.1 q.2 x) (𝓝 z ×ˢ f) (𝓝 a)) :
    Reads (𝓝 z ×ˢ f) (fun q => R q.1 q.2) (weak f (R z)) := by
  let A (q : Z × ι) := R q.1 q.2
  have hw : Reads (𝓝 z ×ˢ f) A (weak (𝓝 z ×ˢ f) A) := weak_of_dense hM hL hd ht
  have hy : Tendsto (fun i => (z,i)) f (𝓝 z ×ˢ f) := tendsto_const_nhds.prodMk tendsto_id
  have hv : Reads f (R z) (weak (𝓝 z ×ˢ f) A) := fun x => (hw x).comp hy
  rw [hv.unique]
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
