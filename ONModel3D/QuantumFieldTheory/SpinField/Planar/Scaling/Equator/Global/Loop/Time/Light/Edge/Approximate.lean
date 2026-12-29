module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Core
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Equicontinuity

/-! # Strong approximation by fixed digit matrices after one genuine transfer -/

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
open Ultra

attribute [local irreducible] restrict sampleAtom

variable {W : Ultrafilter (ℕ × ℕ)} {B : Finset Sweep.Site} {i : ℕ}
  {s t : Finset Bit} {X Y : operators Wave.Layer} {K J : ℝ} {d : ℕ}

open scoped NNReal

private theorem strong_span {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Set H} (hd : (Submodule.span ℂ D).topologicalClosure = ⊤)
    (F : ℕ → H →L[ℂ] H) (T : H →L[ℂ] H) {K : ℝ} (hf : ∀ n, ‖F n‖ ≤ K)
    (h : ∀ x ∈ D, Tendsto (fun n => F n x) atTop (𝓝 (T x))) (x : H) :
    Tendsto (fun n => F n x) atTop (𝓝 (T x)) := by
  let C : ℝ≥0 := ⟨K,(norm_nonneg _).trans (hf 0)⟩
  have he : Equicontinuous (fun n y => F n y) :=
    (LipschitzWith.uniformEquicontinuous _ C fun n =>
      (F n).lipschitzWith.weaken (show ‖F n‖₊ ≤ C from hf n)).equicontinuous
  let Q (y : H) := Tendsto (fun n => F n y) atTop (𝓝 (T y))
  have hm : (Submodule.span ℂ D : Set H) ⊆ {y | Q y} := by
    intro y hy
    refine Submodule.span_induction (p := fun z _ => Q z) h ?_ ?_ ?_ hy
    · simp only [Q,map_zero,tendsto_const_nhds]
    · intro a b _ _ ha hb
      unfold Q at *
      simpa only [map_add] using ha.add hb
    · intro c a _ ha
      unfold Q at *
      simpa only [map_smul] using ha.const_smul c
  have hx : x ∈ (Submodule.span ℂ D).topologicalClosure := by rw [hd]; exact Submodule.mem_top
  exact closure_minimal hm (he.isClosed_setOfPred_tendsto T.continuous) hx

set_option maxHeartbeats 680000 in
theorem truncated_step_error (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K)
    {T : Whole ν →L[ℂ] Whole ν} (h : Truncates ν W i B K d X T)
    (z : Row s) (hd : ∀ j ∈ s, j.2 < d) :
    ‖step hν (rowWeak ν W i X (atom ν z)) - step hν (T (atom ν z))‖ ≤ 4*K*budget B d := by
  obtain ⟨N,hN,hr,he⟩ := h
  have h₁ := row_strong hν hW hX (atom ν z)
  have h₂ := back_of_strong hν i hW (fun q => Coarse.act (block d B) (N q) (i,q))
    (atom ν z) (T (atom ν z)) (he _)
  have hb := ((((atom_limit hν (pure i) z).comp (eventually_row hW i)).const_mul
    (2*K)).add_const (4*K*budget B d))
  rw [mul_zero,zero_add] at hb
  exact le_of_tendsto_of_tendsto (h₁.sub h₂).norm hb (row_back hν hW hK z hd N hN hr)

set_option maxHeartbeats 680000 in
theorem fixed_after_step (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K)
    (x : Whole ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, Fixed hν B K T ∧
      ‖step hν (T x) - step hν (rowWeak ν W i X x)‖ < ε := by
  obtain ⟨T,hT,h⟩ := truncations hν hW hX hK
  let F (m : ℕ) := (step hν).comp (T m)
  have hf (m : ℕ) : ‖F m‖ ≤ K :=
    ((step hν).opNorm_comp_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (step_norm hν)).trans (Fixed.bound hν (hT m)))
  have ht : Tendsto (fun m => F m x) atTop (𝓝 (step hν (rowWeak ν W i X x))) := by
    refine strong_span (atom_dense ν) F ((step hν).comp (rowWeak ν W i X)) hf ?_ x
    rintro _ ⟨a,z,rfl⟩
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have he := (tendsto_budget B).const_mul (4*K)
    rw [mul_zero] at he
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [avoid a] with m hm
    rw [norm_sub_rev]
    exact truncated_step_error hν hW hX hK (h m) z hm
  obtain ⟨m,hm⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually_lt_const hε).exists
  exact ⟨T m,hT m,hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
