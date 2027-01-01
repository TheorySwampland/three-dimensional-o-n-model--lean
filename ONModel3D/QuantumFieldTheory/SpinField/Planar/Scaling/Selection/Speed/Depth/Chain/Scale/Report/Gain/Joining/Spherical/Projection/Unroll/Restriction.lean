module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Test

/-! Registered measured identities extend from the priced atoms
to all supported normal measures. The extension is by bounded
measurable tests, without any atomic approximation in variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

open Finset
open Letter.Period.Magnetic.Initial (Tested)

theorem on_support {I : Type} {q : I → Space} {S : Finset I} {s : ℝ}
    {x : N Graph} (hx : M.forget q s S (M.restrict q s S x) = x)
    {f g : N Graph → ℝ} (hf : Tested f) (hg : Tested g)
    (he : ∀ z : M.Label q s S, f (M.raw s z.val) = g (M.raw s z.val)) :
    f x = g x := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  rw [hP,hQ,← hx,Model.forget,N.eval_reindex,N.eval_reindex]
  refine congrArg (N.eval _ _) (Table.ext fun z => ?_)
  have hh := he z
  simp only [hP,hQ,Model.raw,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac] at hh
  rw [N.pre_apply,N.pre_apply]
  exact mul_left_cancel₀ (M.price_pos _ _).ne' hh

theorem tested_sum {ι : Type} (s : Finset ι) (f : ι → N Graph → ℝ)
    (h : ∀ i ∈ s, Tested (f i)) : Tested (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Tested.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

variable [Fintype κ] {H : ℝ} (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)
    (δ : ℝ)

theorem test_row {i : ℕ} (hi : i ≤ m) (L : (κ → ℝ) →ₗ[ℝ] ℝ) :
    Tested (fun z => L (sampled h x q δ i z)) := by
  have he (y : κ → ℝ) : L y = ∑ k, L (Pi.single k 1) * y k := by
    have hw : (∑ k, y k • Pi.single k (1:ℝ)) = y := by
      ext j
      simp [Pi.single_apply]
    exact ((congrArg L hw).symm.trans (map_sum L _ _)).trans
      (sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul,mul_comm])
  have eqf : (fun z => L (sampled h x q δ i z)) =
      fun z => ∑ k, L (Pi.single k 1) * sampled h x q δ i z k := funext fun _ => he _
  rw [eqf]
  exact Tested.sum _ (P := fun k z => L (Pi.single k 1) * sampled h x q δ i z k)
    fun k => (sampled_test h x q δ hi k).mul _

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
