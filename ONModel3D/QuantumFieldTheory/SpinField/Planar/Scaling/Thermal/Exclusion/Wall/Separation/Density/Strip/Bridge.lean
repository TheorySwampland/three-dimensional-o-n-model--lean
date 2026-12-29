module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Trace

/-! Exterior radial pairing on time-separated products determines
the pairing on every exterior compact product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory Critical QFTInfra.Foundation Uniqueness
open Critical.Interaction (Kernel)
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Collision (HasProducts)
open NonGaussian (betaChi)
open Current.Lattice.Unique (Within image)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Atom raw reflected radial)
open Stress (ConformalLaw magneticExtension)
open Stress.Fixed (IsBoundedObservable)
open Bridge.Outward (mixed rescale Represents)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {ι : Type} {l : Filter ι} {j : ι → ℕ} {d : ℕ} {c C : ℝ} {K : Kernel 2}
    {Z : ι → Reading} {a w Δ : ℝ} {e : Fin 3} {O : Set (Point 2)}
    {x : Point 2} {r : Spacing} {A : Block}
    {hm : HasProducts (rescale Q c)} {ξ : Stress.Shear.Positive.Magnetic K Δ}

def TimedRepresents (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (O : Set (Point 2)) (Z : ι → Reading) (e : Fin 3) (a w : ℝ)
    (x : Point 2) (r : Spacing) (c : ℝ)
    (hm : HasProducts (rescale Q c)) (ξ : Stress.Shear.Positive.Magnetic K Δ) : Prop :=
  ∀ A : Block, Within O A → Timed e a w A →
    ∃ b : Atom, raw hm A = reflected hm Δ x r b ∧
      Tendsto (mixed h j Z A) l (𝓝 ((c ^ A.n)⁻¹ * ⟪ξ,radial K Δ b.val⟫))

private theorem mixed_sum (hS : IsRawField S) (hZ : ∀ i, IsBoundedObservable (Z i))
    (hA : Within O A) (n : ℕ) (i : ι) :
    mixed h j Z (filtered e a w n hA) i =
      ∑ v ∈ cells A n, mixed h j Z (cell e a w n hA v) i := by
  unfold mixed
  simp_rw [filtered_sum,Finset.mul_sum]
  exact integral_finsetSum _ fun _ _ => Bridge.Outward.integrable_word h hS (hZ i) _ _

private theorem limit_of_approximation {F : ℕ → ι → ℝ} {g : ι → ℝ} {b : ℕ → ℝ} {γ : ℝ}
    (hF : ∀ n, Tendsto (F n) l (𝓝 (b n))) (hb : Tendsto b atTop (𝓝 γ))
    (he : Tendsto (fun t : ℕ × ι => g t.2 - F t.1 t.2) (atTop.curry l) (𝓝 0)) :
    Tendsto g l (𝓝 γ) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε/3 := by positivity
  have hh := eventually_curry_iff.mp (Metric.tendsto_nhds.mp he (ε/3) hε')
  obtain ⟨n,hn,hn'⟩ := (hh.and (Metric.tendsto_nhds.mp hb (ε/3) hε')).exists
  filter_upwards [hn,Metric.tendsto_nhds.mp (hF n) (ε/3) hε'] with i hi hi'
  have hdist : dist (g i) (F n i) < ε/3 := by
    simpa only [Real.dist_eq,sub_zero] using hi
  calc
    dist (g i) γ ≤ dist (g i) (F n i) + dist (F n i) γ := dist_triangle ..
    _ ≤ dist (g i) (F n i) + (dist (F n i) (b n) + dist (b n) γ) :=
      add_le_add_right (dist_triangle ..) _
    _ < ε := by linarith

theorem TimedRepresents.extend
    (ht : TimedRepresents h l j (Chart.exterior d) Z e a w x r c hm ξ)
    (hw : 0 < w) (hprice : HalfPrice h l j d c C Z)
    (hZ : ∀ i, IsBoundedObservable (Z i)) (hpos : ∀ i σ, 0 ≤ Z i σ)
    (hc : 0 < c) (hC : 0 ≤ C) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) (hk : RepresentsCompactMoments (rescale Q c) K)
    (hl : ConformalLaw (rescale Q c) Δ)
    (hK : (magneticExtension K).IsConformal (fun _ => Δ))
    (ho : Chart.exterior d ⊆ Bridge.Outward.outside x r) :
    Represents h l j (Chart.exterior d) Z x r c hm ξ := by
  intro A hA
  let P₀ := Bridge.Outward.product hm Δ (hA.mono ho)
  let P (n : ℕ) := Bridge.Outward.product hm Δ (filtered_within e a w n (hA.mono ho))
  let T := image K hm Δ x r
  obtain ⟨b,hb⟩ := Current.Lattice.Unique.exists_reflected hm Δ (hA.mono ho)
  refine ⟨b,hb,?_⟩
  rw [← Bridge.Outward.single hm hk hl hK (hA.mono ho) b hb]
  change Tendsto (mixed h j Z A) l (𝓝 ((c ^ A.n)⁻¹ * ⟪ξ,T P₀⟫))
  have hP : Tendsto P atTop (𝓝 P₀) :=
    tendsto_subtype_rng.mpr (raw_tendsto hm hk hw (hA.mono ho))
  have hTP : Tendsto (fun n => T (P n)) atTop (𝓝 (T P₀)) := (T.continuous.tendsto P₀).comp hP
  have hPair := ((tendsto_const_nhds (x := ξ)).inner (𝕜 := ℝ) hTP).const_mul ((c ^ A.n)⁻¹)
  have hLn (n : ℕ) : Tendsto (mixed h j Z (filtered e a w n hA)) l
      (𝓝 ((c ^ A.n)⁻¹ * ⟪ξ,T (P n)⟫)) := by
    let V v := Bridge.Outward.product hm Δ ((cell_within e a w n hA v).mono ho)
    have hp : P n = ∑ v ∈ cells A n, V v := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact raw_sum hm hA n
    rw [funext (mixed_sum hS hZ hA n), hp,map_sum,inner_sum,Finset.mul_sum]
    refine tendsto_finsetSum _ fun v _ => ?_
    obtain ⟨b',hb',hlim⟩ := ht _ (cell_within e a w n hA v) (timed e a w n hA v hw)
    rw [Bridge.Outward.single hm hk hl hK ((cell_within e a w n hA v).mono ho) b' hb']
    exact hlim
  exact limit_of_approximation hLn hPair (hprice.mixed_error hZ hpos hc hC hν hS hj hk hw hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
