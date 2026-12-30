module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Report.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Test

/-! A report for a possibly thick remote table still has
magnetic inner densities. The face forecast is kept independent
of the chosen relay radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open Recovery (location)
open Recovery.Block (Contains Generates)
open Recovery.Cell (read Row)
open Metric (ball)
open NonGaussian (betaChi)
open Turn (center level size_limit level_limit face bandAt)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open Forward (Forecast Layout Split letter key letter_on key_measurable indexed_forecast)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d a : ℝ} {D E : Set (Point 2)} {b c : ℕ → Recovery.Cut}
    {U : Ultrafilter ℕ} {m k : ℕ} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {P : ι → Pair} {W : Ultrafilter ι} {R : ℕ → Set Site}

open Forward.Region (localSet chamber interior rim_exterior)
open Forward (Accepts accepts_of_products refresh_tail)

variable {A : ι → Set Site}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Patch.Spin} {G : Ξ → Field 2}

namespace Record

variable (q : Record h U t w s R d)

def output (n : ℕ) (i : Fin q.count) (σ : Patch.Spin) :=
  q.p n (key h q.labels.b q.labels.c q.labels.m q.labels.k n σ) i

theorem split (hS : IsRawField S) (n : ℕ) : Split (q.output n) := by
  refine ⟨fun i => ?_,fun _ => q.sum n _⟩
  exact ⟨(measurable_of_countable (fun z => q.p n z i)).comp
    (key_measurable h hS _ _ _ _ _),fun _ => q.bound _ _ _⟩

theorem exterior (hS : IsRawField S) (hw : 0 < w) (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ r, DependsOn (q.output n r) (chamber t u w n : Set Site)ᶜ := by
  filter_upwards [Forward.Region.outside h ht (by positivity : 0 < 3*w/4)
    (by linarith : 3*w/4 < 11*w/10),letter_on h hS q.labels.generates_left q.labels.m,
    letter_on h hS q.labels.generates_right q.labels.k] with n hn hb hc r
  have h₁ : Collar.table h q.labels.left n ⊆ (chamber t u w n : Set Site)ᶜ :=
    fun _ hx hy => (q.labels.left_outer hx).1.not_ge (Metric.mem_ball.mp (hn hy)).le
  have h₂ : Collar.table h q.labels.right n ⊆ (chamber t u w n : Set Site)ᶜ :=
    fun _ hx hy => (q.labels.right_outer hx).1.not_ge (Metric.mem_ball.mp (hn hy)).le
  exact fun _ _ he => congrArg₂ (fun x y => q.p n (x,y) r)
    (hb.mono h₁ he) (hc.mono h₂ he)

theorem inner (r : Collar.Sample h ρ π G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j (W : Filter ι) atTop) (hf : Collar.Forecast h W j t (face h t w s ∘ j) A)
    (hm : ∀ᶠ i in (W : Filter ι), 0 < ((fieldMeasure (P i)).mass : ℝ))
    (hp : Accepts h W j t w s P) (v : Fin q.count) :
    InnerDensity h W j t (face h t w s ∘ j) (sourceScale ∘ P)
      (fun i σ => unitSource (P i) σ * q.output (j i) v σ) := by
  have ha := hp q.gap q.pos q.labels.left q.labels.right q.labels.left_open q.labels.right_open
    q.labels.left_outer q.labels.right_outer _ _ q.labels.generates_left q.labels.generates_right
    q.labels.m q.labels.k
  refine Margin.outcome ha ?_ (y := fun i k => q.p (j i) k v)
    (fun _ _ => q.bound _ _ _) r hν hS hj hf hm
  intro k i
  refine ⟨Measurable.ite ((key_measurable h hS _ _ _ _ (j i)) (measurableSet_singleton k))
    measurable_const measurable_const,fun σ => ?_⟩
  unfold Margin.flag
  split <;> simp

end Record

theorem Aperture.trial (f : Aperture h t w s R)
    (r : Collar.Sample h ρ π G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hj : Tendsto j (W : Filter ι) atTop) (hf : Collar.Forecast h W j t (face h t w s ∘ j) A)
    (hm : ∀ᶠ i in (W : Filter ι), 0 < ((fieldMeasure (P i)).mass : ℝ))
    (hp : Turn.Tests h W j t w s w P)
    (hz : ∀ᶠ i in (W : Filter ι), DependsOn (P i).source
      (Collar.table h (ball (center t) (w/2)) (j i)))
    (he : Dominates W (fun i => (Collar.table h (ball (center t) (w/2)) (j i))ᶜ)
      (fun _ => vacuum) (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure)) :
    Patch.Trial h W j t (face h t w s ∘ j) (remote h t w s R ∘ j)
      (bandAt h t w s ∘ j) (whole h t w s R ∘ j) P := by
  have hw := f.width
  have ht := f.pos
  have h₀ : ∀ᶠ i in (W : Filter ι),
      DependsOn (unitSource (P i)) (chamber t u w (j i) : Set Site) := by
    filter_upwards [hz,hj.eventually (interior h hw ht)] with i hx hy
    exact fun _ _ e => congrArg (· / (‖(P i).X * (P i).Y‖ + 1)) (hx.mono hy e)
  intro ε hε
  obtain ⟨M,hM,hcap⟩ := refresh_tail (I := chamber t u w ∘ j) hm
    (h₀.and (hj.eventually (rim_exterior h hw ht))) he (by positivity : 0 < ε/4)
  let d := min 1 (ε/(16*M))
  have hd : 0 < d := by unfold d; positivity
  have hsmall : M * (8*d) ≤ ε/2 := by
    have ha := (le_div_iff₀ (by positivity : 0 < 16*M)).mp
      (min_le_right 1 (ε/(16*M)))
    unfold d
    linarith only [ha]
  have hu : (W.map j : Filter ℕ) ≤ atTop := hj
  have hmj : Tendsto j (W : Filter ι) (W.map j : Filter ℕ) := tendsto_map
  obtain ⟨q⟩ := f.report hu hν hS hQ hd (min_le_left ..)
  refine ⟨q.count,fun v i => q.output (j i) v,fun v i => (q.split hS (j i)).1 v,
    fun i => (q.split hS (j i)).2,q.inner r hν hS hj hf hm (accepts_of_products hS hj hp),?_⟩
  filter_upwards [hm,h₀,hcap,hmj.eventually q.forecast,
    hj.eventually (q.exterior hS hw ht),hj.eventually f.layout]
    with i hm' hu' hc hq hw' hr X hx hd'
  have hf' : Forecast (localSet h t w s (j i)) (bandAt h t w s (j i))
      (R (j i)) (q.output (j i)) (8*d) := hq
  refine (hr.full hm' hu' hf' (q.split hS (j i)) hw' Set.subset_union_right
    Set.Subset.rfl hM X hx hd').trans_lt ?_
  exact (add_lt_add_of_le_of_lt hsmall (mul_lt_mul_of_pos_left hc (by norm_num : (0:ℝ) < 2))).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass
end
