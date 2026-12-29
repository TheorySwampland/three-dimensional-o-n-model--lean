module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point

open Critical Filter MeasureTheory NonGaussian Stress
open QFTInfra.Foundation
open Equator.Rigid (normalizedLaw axialUnit)
open Recovery.Layer.Match.Sphere (unit)
open Letter.Packet.Field.Plane (remote)
open Letter.Packet.Field.Radial (System interior)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw)
open Stress.Shear.Net.Law (product_ae memLp_product)
open Recovery.Strong.Exterior (Cylinder of_finite)
open scoped Topology RealInnerProductSpace

/-- Clipped polynomial readings are finite magnetic cylinders on the
same open region, even when two window labels coincide. -/
theorem clipped {b : Block} (hb : b.compact)
    (hout : ∀ j y, y ∈ tsupport ⇑(b.f j) → 1 < radius y) {T : ℝ} (hT : 0 ≤ T) :
    Cylinder (remote 0 unit) (fun ω => Trim.clip T (b.value ω)) := by
  have hsite (j : Fin b.n) : tsupport ⇑(b.tests j) ⊆ remote 0 unit := by
    intro y hy
    change 1 < Critical.Interaction.radius (y - 0)
    rw [sub_zero,Stress.Geometry.interaction_radius]
    exact hout j y (Stress.Geometry.Probe.component_support (b.l j) (b.f j) hy)
  let f (j : Fin b.n) : Recovery.Strong.Magnetic.Window (remote 0 unit) :=
    ⟨b.tests j,b.tests_compact hb j,hsite j⟩
  refine of_finite f (fun y => Trim.clip T (∏ j, y j)) ?_ (M := T) ?_
  · exact continuous_const.max (continuous_const.min
      (continuous_finsetProd _ (fun j _ => continuous_apply j)))
  intro y
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hT) (min_le_left _ _)⟩

private theorem clip_limit {μ : FieldLaw 2} (hm : Collision.HasProducts μ)
    (v : Lp ℝ 2 μ.toMeasure) (b : Block) :
    Tendsto (fun T => ∫ ω, v ω * Trim.clip T (b.value ω) ∂μ.toMeasure)
      atTop (𝓝 ⟪v,raw hm b⟫) := by
  have he : ⟪v,raw hm b⟫ = ∫ ω, v ω * b.value ω ∂μ.toMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have hv : ⇑(raw hm b) =ᵐ[μ.toMeasure] b.value := product_ae hm b.tests
    filter_upwards [hv] with ω hω
    rw [Real.inner_apply,hω,mul_comm]
  have hb : MemLp b.value 2 μ.toMeasure := memLp_product hm b.tests
  have hi : Integrable (fun ω => |v ω * b.value ω|) μ.toMeasure :=
    ((Lp.memLp v).integrable_mul hb).abs
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact .of_forall fun T => (Lp.aestronglyMeasurable v).mul
      ((show Continuous (Trim.clip T) from
        continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
          hb.aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    refine .of_forall fun ω => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _)
    · exact (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans hT)
        (neg_abs_le _)).trans (le_max_right _ _)
    exact max_le ((neg_nonpos.mpr hT).trans (abs_nonneg _))
      ((min_le_right _ _).trans (le_abs_self _))
  refine .of_forall fun ω => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop |b.value ω|] with T hT
  obtain ⟨h₁,h₂⟩ := abs_le.mp hT
  rw [Trim.clip,min_eq_right h₂,max_eq_right h₁]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {π : ℕ → Ξ → SpinConfiguration 2}
    {G : Ξ → Field 2} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    {Q : FieldLaw 2} {r N : ℕ → ℕ} {Δ M R t : ℝ} {U : Ultrafilter ℕ}
    {X : ∀ n, Wall.Test (r n)} {P : interior Q 0 unit}

/-- The inner representative tests the original unbounded magnetic
polynomial as well, because the clipping error is controlled in the
outside graph before taking the magnetic limit. -/
theorem smooth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hr : Tendsto r atTop atTop)
    (hs : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R)) (hR : R < 1/64)
    (hx : ∀ᶠ i in atTop, Fixed.prediction (X i).val (r i) ≤ M)
    (q : Recovery.Plane.Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => Recovery.Strong.Mesh.field S (axialUnit hν) (a i)))
    (ht : t < 1/4) (hn : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t))
    (hu : (U : Filter ℕ) ≤ atTop) (s : System Q Δ)
    (hP : Presents ν (fun i => (X i).val) ρ π G N U P)
    (b : Block) (hb : b.compact) (hout : ∀ j y, y ∈ tsupport ⇑(b.f j) → 1 < radius y) :
    Tendsto (fun i => ∫ σ, (X i).val σ * Trim.sample S (axialUnit hν) (a i) b σ ∂ν.toMeasure)
      (U : Filter ℕ) (𝓝 ⟪P.val,raw s.regular.products b⟫) := by

  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by linarith
  obtain ⟨T,hT,ha',hb'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((Trim.eventually_bound hν hS hp ha hl hr hs hR X hx b hb hout he).and
      (Metric.tendsto_nhds.mp (clip_limit s.regular.products P.val b) _ he))).exists
  let B := fun ω => Trim.clip T (b.value ω)
  have hB : Cylinder (remote 0 unit) B := clipped hb hout hT
  let Y := Probe.reading hS q (show 1 ≤ unit.val from le_rfl) ht hn hB
  have hY : ⇑Y.magnetic =ᵐ[(normalizedLaw Q).toMeasure] B :=
    (hB.memLp (normalizedLaw Q).toMeasure).coeFn_toLp
  have hpair : ⟪P.val,Y.magnetic⟫ =
      ∫ ω, P.val ω * B ω ∂(normalizedLaw Q).toMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hY] with ω hω
    rw [Real.inner_apply,hω,mul_comm]
  rw [show ∫ ω, P.val ω * Trim.clip T (b.value ω) ∂(normalizedLaw Q).toMeasure =
    ⟪P.val,Y.magnetic⟫ from hpair.symm] at hb'
  filter_upwards [ha'.filter_mono hu,Metric.tendsto_nhds.mp (hP Y) _ he] with n h₁ h₂
  refine (dist_triangle4 _ (response ν (fun i => (X i).val) Y n) ⟪P.val,Y.magnetic⟫ _).trans_lt ?_
  rw [Real.dist_eq _ (response _ _ _ n)]
  exact (add_lt_add (add_lt_add_of_le_of_lt h₁ h₂) hb').trans_eq (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point
end
