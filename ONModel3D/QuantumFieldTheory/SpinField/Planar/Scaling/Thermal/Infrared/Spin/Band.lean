module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering

/-! A closed backward band carries infinitesimal rotations. The primary
condition is imposed on the whole band, before any energy decomposition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

theorem closed_band (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (p : ℝ) : IsClosed (Band G Δ p : Set (Space G Δ)) := by
  apply IsSeqClosed.isClosed
  intro f x hf hx
  choose u hu he using show ∀ n, ∃ v, Backward G Δ p v ∧ v 1 = f n from hf
  have exists_limit (t : ℝ) (ht : UnitRadius t) :
      ∃ y, Tendsto (fun n => u n t) atTop (𝓝 y) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    have hpos := Real.rpow_pos_of_pos ht.1 (-p)
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq _ (div_pos hε hpos)
    refine ⟨n,fun a ha b hb' => ?_⟩
    have hmem (i) : u i t ∈ Band G Δ p := ⟨_,(hu i).shift ht,congrArg (u i) (one_mul _)⟩
    rw [dist_eq_norm]
    refine (band_lower hc hb ((Band G Δ p).sub_mem (hmem a) (hmem b)) ht).trans_lt ?_
    rw [map_sub,(hu a).restore ht,(hu b).restore ht,he,he,← dist_eq_norm,mul_comm]
    exact (lt_div_iff₀ hpos).mp (hn a ha b hb')
  choose! v hv using exists_limit
  refine ⟨v,⟨?_,‖x‖,?_⟩,?_⟩
  · intro s t hs ht
    refine tendsto_nhds_unique (((flow G Δ s).continuous.tendsto _).comp (hv _ (hs.mul ht))) ?_
    exact (hv _ ht).congr fun i => ((hu i).agrees s t hs ht).symm
  · intro t ht
    refine le_of_tendsto_of_tendsto' (hv t ht).norm (hx.norm.mul_const _) fun i => ?_
    rw [← he i]
    exact (hu i).sharp hc hb ht
  exact tendsto_nhds_unique (hv _ unit_one) (hx.congr fun i => (he i).symm)

theorem velocity_band (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (hx : x ∈ Band G Δ p) : angularVelocity G Δ i j x ∈ Band G Δ p := by
  have hd := velocity_deriv hc hb (transverse_bound hc hb) h hx
  apply (closed_band hc hb p).mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp hd)
  exact Eventually.of_forall fun s => (Band G Δ p).smul_mem _ ((Band G Δ p).sub_mem
    (turn_band hc hb h _ hx) (turn_band hc hb h _ hx))

def primaryBand (G : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ) : Submodule ℝ (Space G Δ) where
  carrier := {x | x ∈ Band G Δ p ∧ Lowest x}
  zero_mem' := ⟨(Band G Δ p).zero_mem,fun _ _ => inner_zero_left _⟩
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨(Band G Δ p).add_mem ha hb,fun i f =>
      by rw [inner_add_left,ha' i f,hb' i f,zero_add]⟩
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    exact ⟨(Band G Δ p).smul_mem c ha,fun i f =>
      by rw [real_inner_smul_left,ha' i f,mul_zero]⟩

theorem primary_iff : x ∈ primaryBand G Δ p ↔ x ∈ Band G Δ p ∧ Lowest x := Iff.rfl

theorem velocity_primary (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : i ≠ j) (hx : x ∈ primaryBand G Δ p) :
    angularVelocity G Δ i j x ∈ primaryBand G Δ p := by
  obtain ⟨hu,hh⟩ := primary_iff.mp hx
  refine ⟨velocity_band hc hb h hu,fun k f => ?_⟩
  have hd := (velocity_deriv hc hb (transverse_bound hc hb) h hu).inner ℝ
    (hasDerivAt_const (0:ℝ) (P₀ G Δ k f))
  rw [inner_zero_right,zero_add] at hd
  exact hd.unique ((hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq
    (Eventually.of_forall fun θ => hh.turn hc h θ k f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin
end
