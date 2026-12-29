module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Vary

/-! # Strong convergence after one transfer step on every fixed cylinder -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

open scoped Matrix.Norms.L2Operator

private theorem limit_of_balls {I H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {W : Ultrafilter I} {f : I → H}
    (h : ∀ ε : ℝ, 0 < ε → ∃ y : H, ∀ᶠ q in W, ‖f q - y‖ < ε) :
    ∃ y : H, Tendsto f W (𝓝 y) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  obtain ⟨y,hy⟩ := h (ε/2) (half_pos hε)
  refine ⟨Metric.ball y (ε/2),?_,fun x hx z hz => ?_⟩
  · exact Filter.mem_map.mpr (hy.mono fun q hq => Metric.mem_ball.mpr ((dist_eq_norm _ _).trans_lt hq))
  · have h₁ := Metric.mem_ball.mp hx
    have h₂ := Metric.mem_ball.mp hz
    rw [dist_comm] at h₂
    exact (dist_triangle x y z).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves _))

variable {B : Finset Sweep.Site} {i : ℕ} {W : Ultrafilter (ℕ × ℕ)}
  {X : Ultra.operators Wave.Layer}

set_option maxHeartbeats 540000 in
theorem row_atom (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) {s : Finset Bit} (z : Row s) :
    ∃ y, Tendsto (rowImage hν X i (atom ν z)) W (𝓝 y) := by
  obtain ⟨C,hC⟩ := X.property
  have hb : Tendsto (fun d => 4*C*budget B d) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_budget B).const_mul (4*C)
  refine limit_of_balls fun ε hε => ?_
  obtain ⟨d,hd,hsmall⟩ := ((avoid s).and (hb.eventually_lt_const hε)).exists
  obtain ⟨N,hN,hred⟩ := row_reduced hW hX hC d
  obtain ⟨T,_,hT⟩ := Coarse.vary hν i hW N hN
  let x := atom ν z
  refine ⟨step hν (T x),?_⟩
  let y (q : ℕ × ℕ) := back hν (i,q)
    (Coarse.act (block d B) (N q) (i,q) (restrict ν (i,q) x))
  have h₁ : Tendsto (fun q => 2*C*‖restrict ν (i,q) x - sampleAtom (i,q) z‖ +
      4*C*budget B d) W (𝓝 (4*C*budget B d)) := by
    simpa only [Function.comp_def,mul_zero,zero_add] using
      ((((atom_limit hν (pure i) z).comp (eventually_row hW i)).const_mul (2*C)).add_const
        (4*C*budget B d))
  have h₂ : Tendsto y W (𝓝 (step hν (T x))) :=
    (step hν).continuous.continuousAt.tendsto.comp (hT x).2
  have he := h₁.add (tendsto_iff_norm_sub_tendsto_zero.mp h₂)
  rw [add_zero] at he
  filter_upwards [he.eventually_lt_const hsmall,row_back hν hW hC z hd N hN hred] with q hq hq'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (y q) _).trans_lt
    ((add_le_add hq' le_rfl).trans_lt hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
