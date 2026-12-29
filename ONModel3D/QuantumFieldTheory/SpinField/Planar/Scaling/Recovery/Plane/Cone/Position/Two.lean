module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Digit
import Mathlib.Topology.UniformSpace.Equicontinuity

/-! A single fixed digit matrix approximates the transferred row operator
on two prescribed whole-plane vectors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Row Config)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (Whole step step_norm atom atom_dense)
open scoped Topology NNReal

set_option maxHeartbeats 680000 in
theorem fixed_two {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {X : Ultra.operators Wave.Layer} {n : ℕ} {B : Finset Sweep.Site} {K : ℝ}
    (hX : Plane.rowOn W X n B) (hK : ∀ p, ‖X.val p‖ ≤ K)
    (x y : Whole ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, Edge.Fixed hν B K T ∧
      ‖step hν (T x) - step hν (Edge.rowWeak ν W n X x)‖ < ε ∧
      ‖step hν (T y) - step hν (Edge.rowWeak ν W n X y)‖ < ε := by
  obtain ⟨T,hT,hTr⟩ := Edge.truncations hν hW hX hK
  let F (m : ℕ) := (step hν).comp (T m)
  let G := (step hν).comp (Edge.rowWeak ν W n X)
  have hb (m : ℕ) : ‖F m‖ ≤ K :=
    ((step hν).opNorm_comp_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (step_norm hν)).trans (Edge.Fixed.bound hν (hT m)))
  let K₀ : ℝ≥0 := ⟨K,(norm_nonneg (F 0)).trans (hb 0)⟩
  have hEq : Equicontinuous (fun m z => F m z) :=
    (LipschitzWith.uniformEquicontinuous _ K₀ fun m =>
      (F m).lipschitzWith.weaken (show ‖F m‖₊ ≤ K₀ from hb m)).equicontinuous
  let S : Set (Whole ν) := {z | ∃ (a : Finset Bit) (u : Row a), atom ν u = z}
  let Q (z : Whole ν) := Tendsto (fun m => F m z) atTop (𝓝 (G z))
  have hSeed : ∀ z ∈ S, Q z := by
    rintro _ ⟨a,u,rfl⟩
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have he := (Edge.tendsto_budget B).const_mul (4*K)
    rw [mul_zero] at he
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [Edge.avoid a] with m hm
    rw [norm_sub_rev]
    exact Edge.truncated_step_error hν hW hX hK (hTr m) u hm
  have hSpan : (Submodule.span ℂ S : Set (Whole ν)) ⊆ {z | Q z} := by
    intro z hz
    refine Submodule.span_induction (p := fun w _ => Q w) hSeed ?_ ?_ ?_ hz
    · simp only [Q,map_zero,tendsto_const_nhds]
    · intro a b _ _ ha hb
      unfold Q at *
      simpa only [map_add] using ha.add hb
    · intro c a _ ha
      unfold Q at *
      simpa only [map_smul] using ha.const_smul c
  have hAll (z : Whole ν) : Q z := by
    have hz : z ∈ (Submodule.span ℂ S).topologicalClosure := by
      change z ∈ (Submodule.span ℂ {w | ∃ (a : Finset Bit) (u : Row a), atom ν u = w}).topologicalClosure
      rw [atom_dense]
      exact Submodule.mem_top
    exact closure_minimal hSpan (hEq.isClosed_setOfPred_tendsto G.continuous) hz
  have hsmall (z : Whole ν) : ∀ᶠ m in atTop, ‖F m z - G z‖ < ε :=
    ((tendsto_iff_norm_sub_tendsto_zero.mp (hAll z)).eventually_lt_const hε)
  obtain ⟨m,hx,hy⟩ := ((hsmall x).and (hsmall y)).exists
  exact ⟨T m,hT m,hx,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
