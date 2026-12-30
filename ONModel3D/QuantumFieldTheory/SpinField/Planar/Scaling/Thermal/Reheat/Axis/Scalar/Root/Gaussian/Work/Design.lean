module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Design
import Mathlib.Tactic.Linarith

/-! A common reporting net for tensor convergence and the motion of each
finite magnetic word. Adjacent levels need only the two-mark case. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete.Change.Rigid.More (additional)

/-- All finite marked nets can be separated at a depth independent of the
number of marks. The prefactor may depend on their number. -/
def Screened (d : Design) : Prop :=
  1 < d.A ∧ ∃ (a θ : ℝ) (P : ℕ → ℝ), 0 < a ∧ 0 < θ ∧ ∀ m, 1 ≤ P m ∧ Work.Uniform d m a (P m) θ

theorem screened_of_shellAverage (ht : Current.BoundedTwist) (S : LatticeFamily)
    (K : Set (FieldLaw 2)) (hs : Detect.Mesh.Root.Block.ShellAverage) :
    ∃ (d : Design) (H : ℝ), 0 ≤ H ∧ d.Settled S K H 0 1 ∧ d.Screened := by
  obtain ⟨ε,B,hb⟩ := Mesh.Root.Probe.exceptions
  obtain ⟨ξ,hξ,hp⟩ := Detect.Mesh.Root.Block.sparseControl ht hb.small
  obtain ⟨γ,c₁,C₁,hγ,hγ',hc₁,hC₁,hrev⟩ := Detect.reverseMoment ht
  obtain ⟨η,hη,c,hc,C,_,hg⟩ := Length.Remote.growth ht
  have hr := Detect.Mesh.Root.Pulse.residualFamily ht hη hc hg
  obtain ⟨m,D,hm,hD,hDm,hl⟩ := Detect.Mesh.Root.Block.localEstimate hη hc hg hs hr hξ
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 4).and hl).exists
  have hk₀ : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨θ,hθ,hθ'⟩ := hk' hk₀
  let d : Design := ⟨k,hk₀,D,1,1,2/γ,one_pos,one_pos,by norm_num,by positivity⟩
  let P := fun q => max 1 (Mesh.Root.Block.price B (additional q))
  have hP (q) : 1 ≤ P q := le_max_left _ _
  have hu (q) : Work.Uniform d q (Mesh.Root.Block.rate m) (P q) θ :=
    Work.uniform q hb hp hD hDm (by linarith only [hm]) hθ'
  have ha := Mesh.Root.Block.rate_pos (hD.trans_le hDm)
  have hA : 1 < d.A * γ := by
    change 1 < 2 / γ * γ
    rw [div_mul_cancel₀ _ hγ.ne']
    exact one_lt_two
  obtain ⟨H,hH,hh⟩ := d.settled_of_uniform ha (hP 2) hθ (hu 2).pair
    (rotated ht S K d.window hk) hγ hγ' hc₁ hC₁ hrev hA
  exact ⟨d,H,hH,hh,hA.trans_le (mul_le_of_le_one_right d.hA hγ'),_,_,P,ha,hθ,fun m => ⟨hP m,hu m⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
