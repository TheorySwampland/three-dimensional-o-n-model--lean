module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Pair

/-! The second-order derivative error and the weighted word error
both vanish along the original continuous mesh. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed.Construction
open Trace.Source.Local.Report
open Trace (Motion)
open Selection Selection.Observation Selection.Observation.Estimate
open Ward
open Discrete.Common
open Discrete.Cover
open Discrete.Change.Coarse (trajectory)
open Speed (spacing error)
open Mesh
open Mesh.Root (Nets)
open scoped Topology

variable {ν : Grid.Law} {S : LatticeFamily} {α κ A D β P ξ σ d : ℝ} {k m : ℕ}

theorem transport_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : TensorWindow (trajectory ν k hk D α κ A) ξ)
    (i : Separate.Test) (hn : 0 < i.n)
    (hu : Discrete.Change.Rigid.More.Uniform i.n ν (Grid.Window.standard k hk) k D β P)
    (h : ℝ) (hh : 0 < h) (h₁ : h ≤ 1) (hi : FixedRadius ν i h) (q : Motion) :
    Tendsto (fun t => transport (boxLaw hν S t) q i -
      weighted ν q (spacing t) (trajectory ν k hk D α κ A t) (wordRadius (spacing t) h)
        (horizon (spacing t) (error ξ t ^ σ)) (Contact.width ξ (3*σ) t) i) atTop (𝓝 0) := by
  obtain ⟨C,_,hd⟩ := derivative_error hν hS q i
  have hw := word_estimated hν hk hc hr hp hA hsize hβ hP hξ hξ₁ hσ hδ ht i hn hu h hh h₁ hi
  have hs : Tendsto (fun t => (spacing t).val) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have he : Tendsto (error ξ) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop hξ)
  have hb := ((hs.pow 2).const_mul C).add
    ((he.const_mul 2).const_mul (∏ j, Contact.size (i.f j)))
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero,mul_zero,add_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hw,hs.eventually_le_const zero_lt_one] with t ht hs
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (derivative ν q (spacing t) i) _).trans (add_le_add (hd t hs) (ht q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
