module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Scale.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Panel.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Supply

/-! Choose a thermal report order at each fixed public spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open Stress.Fixed.Construction.Mesh
open NonGaussian QFTInfra.Foundation
open Equator.Trace.Source.Local.Report.External.Shell (localSize)
open Chain.Variation (ModestAt modest)
open External.Shell (Equipped)

variable {S : LatticeFamily} {Q : FieldLaw 2}

/-- All table sizes and costs are chosen before the spin lattice. -/
structure Order (d : Design) (m : ℕ) (h : ℝ) (L : ℕ) : Prop where
  large : 1 ≤ h * Real.exp L
  regular : ModestAt d.window d.k L
  radialCost : Chain.Report.floorCost Chain.Marked.radial 4 ≤ L
  radialRegular : ModestAt Chain.Marked.radial 4 L
  motion : Response.Probe.MotionAt L
  localBound : localSize d.k m (depth d.A h) ≤ L
  scope : 2 * Response.Price.span h⁻¹ ≤ Real.exp L / 32
  size : depth d.A h ≤ L

theorem order (d : Design) (m : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᶠ L : ℕ in atTop, Order d m h L := by
  have hl := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := Real.tendsto_exp_atTop.comp hl
  filter_upwards [he.eventually_ge_atTop h⁻¹,hl.eventually (modest d.window d.hk),
    hl.eventually_ge_atTop (Chain.Report.floorCost Chain.Marked.radial 4),
    hl.eventually (modest Chain.Marked.radial (by norm_num : (4 : ℝ) ≤ 4)),
    hl.eventually Response.Probe.eventually_motionAt,
    hl.eventually_ge_atTop (localSize d.k m (depth d.A h)),
    he.eventually_ge_atTop (2 * Response.Price.span h⁻¹ * 32),
    hl.eventually_ge_atTop (depth d.A h)] with L h₁ hr hc hm ht hb hs hd
  exact ⟨((inv_le_iff_one_le_mul₀ hh).mp h₁).trans_eq (mul_comm ..),hr,hc,hm,ht,hb,
    (le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr hs,hd⟩

theorem Sequence.equip (r : Sequence S Q) (d : Design)
    (hr : Design.Rotated S (family S) d.window d.k) {η c C : ℝ}
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hA : 1 < d.A) (m : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop, ∃ (D : ℝ) (L : ℕ),
      ∀ e : ℝ, 0 < e → e ≤ h⁻¹ →
        Equipped (r.b i) (XY.freeState (r.b i)) d.window (fun _ => r.z i)
          d.k m (r.n i) h (depth d.A h) e D L := by
  obtain ⟨B,_,hb⟩ := r.unit_bound hg hη hc
  have hu : Tendsto (fun h : ℝ => h^2 * B) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := Response.Coarse.tendsto_spacing
    simpa using (h₀.pow 2).mul_const B
  filter_upwards [Response.Coarse.positive,Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/128),
    hu.eventually_le_const zero_lt_one,
    (Response.Annulus.cutoff (zero_lt_one.trans hA)).eventually_ge_atTop 524288]
    with h hh hu hB hM
  obtain ⟨L,⟨D,hD⟩,hL⟩ := (hr.and (order d m hh)).exists
  filter_upwards [hD h hh Q ⟨_,_,_,r.real⟩ r.b _ r.z r.real,hb] with i hs hi
  refine ⟨D,L,fun e he he' => ?_⟩
  have hs' := hs (r.n i * h) (by simp [r.radius,mul_comm]) (by
    simp only [Function.comp_apply,r.radius]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu.2]) (Nat.cast_nonneg _))
  have hpos := (Length.input (r.b i)).positive.twoPoint_nonneg
  refine ⟨External.setting hpos (r.lattice i) hh (by linarith only [hu.2]) hB hi hL.large
    hs' hL.regular hL.radialCost hL.radialRegular,hL.motion,hL.localBound,?_,hM,hL.size,he⟩
  exact le_trans (by unfold Response.Price.span; linarith only [he']) hL.scope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
