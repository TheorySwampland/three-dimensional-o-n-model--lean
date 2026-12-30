module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Smear.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Window.Placed

/-! Uniformly bound the defect of the integrated thermal word law with a prescribed tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open Stress.Fixed.Construction.Mesh
open NonGaussian QFTInfra.Foundation
open Stress (position)
open Selection.Network.Eliminate.Origin.Cap.Traction (Room Steady side roots side_bounds position_norm smooth_bound)
open Equator.Trace.Source.Local.Report.External (Region Supported)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity probe)
open Selection.Observation.Estimate.Ward.Detector (point)
open Selection.Network.Eliminate.Origin.Cap.Law (Spread)

variable {m : ℕ} {f : Fin m → RealTest} {v : Fin m → Point 2} {P : Potential} {r D : ℝ}
open Stress.Fixed (Observable)
open Selection.Network.Eliminate.Origin.Cap.Traction (places weigh word word_sum weight_bound)
open Equator.Trace.Source.Local.Report.External.Shell (drift)
open Selection.Observation.Estimate.Discrete.Common.Stokes (pairing continuous_probe linearArray)
open Response.Root (Scale)

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ} {d : Design}

def Sequence.drive (q : Sequence S Q) (i : ℕ) (h : ℝ) (l : Fin m → Fin 2)
    (hf : ∀ k, HasCompactSupport ⇑(f k)) (v : Config 2 m) :=
  ∑ x ∈ places (mesh (q.n i)) hf,
    weigh (mesh (q.n i)) f x * drift (XY.freeState (q.b i)) (fun _ => q.z i)
      (q.n i) h (point (mesh (q.n i)) ∘ x) v l

def Sequence.work (q : Sequence S Q) (d : Design) (i : ℕ) (h : ℝ) (l : Fin m → Fin 2)
    (hf : ∀ k, HasCompactSupport ⇑(f k)) (P : Potential) (r D : ℝ) :=
  linear d (q.b i) (q.n i) h P (Selection.Network.Eliminate.Origin.Cap.Traction.roots f r D (q.n i))
    (word S (fun _ => q.z i) h (mesh (q.n i)) hf l)

theorem Sequence.balance (q : Sequence S Q) (ht : Current.BoundedTwist)
    (hd : d.Screened) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (l : Fin m → Fin 2) (hf : Steady f v P) (hr : Room f v P r D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      |q.drive i h l hf.compact v - q.work d i h l hf.compact P r D| ≤ ε := by
  obtain ⟨K,hK,hb⟩ := smooth_bound P
  obtain ⟨E,hE,hw⟩ := weight_bound q.real.fine hf.compact
  have hr' := hr.radius
  have hD := hr.size
  have hδ : 0 < ε/E := div_pos hε hE
  filter_upwards [placed (A := d.A) hr hb,q.motion ht hd hg hη hc m 1 hK,
    q.linearized d hg hη hc hC (ρ := min 1 (r/24)) (by positivity) (min_le_left ..)
      (show 0 < D+2 by positivity) hK m (half_pos hδ),
    Response.Coarse.tendsto_spacing.eventually_le_const (half_pos hδ),
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop (D+2),Response.Root.coarse_scale d.hA]
    with h hpl hm hl hs hi hsc
  filter_upwards [hm,hl,hw,q.fine.eventually hsc] with i hm hl hw hsc
  rw [drive,work,linear_word hS hsc,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun x => |weigh (mesh (q.n i)) f x| * (ε/E))
    fun x hx => ?_).trans ?_
  · rw [← mul_sub,abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hpos := q.lattice i
    have hN := (side_bounds hD hpos).2.2
    have hp := hpl _ hpos x (fun k => subset_tsupport _
      ((finite_position_support _ (hf.compact k)).mem_toFinset.mp (Fintype.mem_piFinset.mp hx k)))
    have hn : (0:ℝ) < (side D (q.n i):ℝ)/q.n i :=
      div_pos (Nat.cast_pos.mpr hp.positive) (Nat.cast_pos.mpr hpos)
    have h₁ := hm hn (hN.trans hi) hp.region hp.inside hp.marks hp.support hp.smooth l
    have h₂ := hl (B := P) hp.positive hN hp.inside hp.spread hp.smooth l
    rw [pow_one] at h₁
    exact ((abs_sub_le _ _ _).trans (add_le_add (h₁.trans hs) h₂)).trans_eq (add_halves _)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hw hδ.le).trans_eq (mul_div_cancel₀ _ hE.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
