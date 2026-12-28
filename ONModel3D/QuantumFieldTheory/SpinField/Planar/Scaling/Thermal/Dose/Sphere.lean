module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Mode

/-! Uniform finite-band and heat-trace estimates for the actual
magnetic radial spaces, one space per realized kernel. The same
wall constant works for all realizations and all choices of the
thermal detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere

open Critical Filter MeasureTheory Stress
open QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fixed.Construction.Visible
open Stress.Multiple
open NonGaussian (betaChi)
open Crossing (Spectrum)
open Uniqueness (Realizes)
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ a e : ℝ}

/-- The one-step eigenvalue detects precisely the true radial
eigenvectors, including all intermediate times. -/
theorem level_iff (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    {x : Space G Δ} :
    x ∈ Selection.Threshold.level (flow G Δ (Real.exp (-1))) e ↔ Eigen G Δ e x := by
  constructor
  · intro hx
    exact Expansion.mode_of_one hc ho (Module.End.mem_eigenspace_iff.mp hx)
  intro hx
  have he := hx _ (Expansion.time_radius zero_le_one)
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,neg_one_mul] at he
  exact Module.End.mem_eigenspace_iff.mpr he

theorem band_eq (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (hf : FiniteDimensional ℝ (Band G Δ e)) :
    Selection.Threshold.band (flow G Δ (Real.exp (-1))) e = Band G Δ e := by
  refine le_antisymm (iSup_le fun t x hx =>
    band_mono t.property ((level_iff hc ho).mp hx).band) ?_
  intro x hx
  let b := Expansion.modes hc ho hf
  have he : x = ∑ i, (b.basis.repr ⟨x,hx⟩) i • (b.basis i).val := by
    have hs := congrArg (fun v : Band G Δ e => v.val) (b.basis.sum_repr ⟨x,hx⟩)
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using hs.symm
  rw [he]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact Selection.Threshold.level_le_band (b.range i).2
    ((level_iff hc ho).mpr (b.law i))

private theorem zero (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    {x : Space G Δ} (ha : 0 ≤ a) (hz : flow G Δ (Real.exp (-a)) x = 0) : x = 0 := by
  let r := fun n : ℕ => Real.exp (-(a / 2^n))
  have hr (n) : UnitRadius (r n) := Expansion.time_radius (by positivity)
  have hv (n) : flow G Δ (r n) x = 0 := by
    induction n with
    | zero => simpa only [r,pow_zero,div_one] using hz
    | succ n ih =>
      have he : r (n+1) * r (n+1) = r n := by
        rw [show r (n+1) = Real.exp (-(a / 2^(n+1))) from rfl,← Real.exp_add]
        unfold r
        congr 1
        rw [pow_succ]
        ring
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [flow_inner hc ho (hr _) (hr _),he,ih,inner_zero_right]
  have ht : Tendsto r atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := a)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2))
    simpa only [r,neg_zero,Real.exp_zero] using h.neg.rexp
  apply Expansion.word_ext
  intro w
  have hs := (scaled_continuous hc w.label w.good one_pos le_rfl).tendsto.comp ht
  rw [scaled_one,← vector_eq_state] at hs
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) hs)
    (tendsto_const_nhds.congr fun i => ?_)
  change ⟪0,vector G Δ w⟫_ℝ = ⟪x,Stress.Insertion.Radial.orbit G Δ (r i) w⟫_ℝ
  rw [← flow_vector hc ho (hr i),← flow_symm hc ho (hr i),hv i]

theorem strict (hc : G.IsConformal (fun _ => Δ)) (ho : BoundedOrbit G Δ)
    (ha : 0 ≤ a) {x : Space G Δ} (hx : x ≠ 0) :
    0 < ⟪x,flow G Δ (Real.exp (-a)) x⟫_ℝ := by
  have h := Expansion.time_radius ha
  rw [← flow_norm_sq hc ho h]
  apply sq_pos_of_ne_zero
  intro he
  have hz := norm_eq_zero.mp he
  have he' := congrArg (flow G Δ (Real.sqrt (Real.exp (-a)))) hz
  rw [flow_mul hc ho h.sqrt h.sqrt,Real.mul_self_sqrt h.1.le,map_zero] at he'
  exact hx (zero hc ho ha he')

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {μ : Spectrum} {hS : IsRawField S}

/-- A single constant for all magnetic bands at all cluster laws. -/
theorem count (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) :
    ∃ C ≥ (1:ℝ), ∀ {u : ℕ → ℕ} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ},
      Realizes ν S f u Q → ∀ (d : Bond.Radial Q Δ μ) (p : ℝ),
      FiniteDimensional ℝ (Band (magneticExtension d.K) Δ p) ∧
      (Module.finrank ℝ (Band (magneticExtension d.K) Δ p) : ℝ) ≤
        Real.exp 1 * C^2 * (256:ℝ)^(2*p) := by
  obtain ⟨C,hC,hw⟩ := Wall.continuousEstimate ht
  refine ⟨C,hC,?_⟩
  intro u Q μ Δ h d p
  refine Volume.dimension_of_rate (conformal d hν hS hf h) (orbit d hν hS hf h)
    (one_pos.trans_le hC) ?_ p
  have he : spin (magneticExtension d.K) = d.K :=
    funext fun m => funext (magneticExtension_spin d.K m)
  rw [he]
  exact determinant d hν hf hb h ht (one_pos.trans_le hC) hw

variable (d : Bond.Radial Q Δ μ)

theorem bands (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) (h : Realizes ν S f u Q)
    (p : ℝ) :
    FiniteDimensional ℝ (Selection.Threshold.band
      (flow (magneticExtension d.K) Δ (Real.exp (-1))) p) := by
  obtain ⟨_,_,hC⟩ := count hν hf hb ht
  have hv := (hC h d p).1
  rw [band_eq (conformal d hν hS hf h) (orbit d hν hS hf h) hv]
  exact hv

theorem compact (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) (h : Realizes ν S f u Q)
    (ha : 0 < a) :
    IsCompactOperator (flow (magneticExtension d.K) Δ (Real.exp (-a))) := by
  obtain ⟨_,_,hC⟩ := count hν hf hb ht
  exact Volume.flow_compact (conformal d hν hS hf h) (orbit d hν hS hf h)
    (fun p => (hC h d p).1) (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))

theorem trace (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) (h : Realizes ν S f u Q)
    (ha : 2 * Real.log 256 < a) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ (ι : Type*) (b : HilbertBasis ι ℝ (Space (magneticExtension d.K) Δ)),
      HasSum (fun i => ⟪b i,flow (magneticExtension d.K) Δ (Real.exp (-a)) (b i)⟫_ℝ) q := by
  obtain ⟨_,_,hC⟩ := count hν hf hb ht
  obtain ⟨q,hq,_,hs⟩ := Volume.heat_hasSum (conformal d hν hS hf h) (orbit d hν hS hf h)
    (by norm_num : (1:ℝ) ≤ 256) (hC h d) ha
  exact ⟨q,hq,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere
end
