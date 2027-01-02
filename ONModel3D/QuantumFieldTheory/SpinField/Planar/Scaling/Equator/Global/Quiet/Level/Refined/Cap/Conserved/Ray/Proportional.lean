module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Injective
import Mathlib.Tactic.Module

/-! Every angularly stable constraint containing a nonzero highest pair of a fixed colour contains all highest pairs of that colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}

open Frequency (TopPair)
open Equator.Rigid (normalizedKernel)
open Selection.Network.Flow (Spectrum)
open Selection.Letter.Packet.Field.Radial (System)
variable {Q : FieldLaw 2} {Δ : ℝ} {m : Fin 2} (s : System Q Δ) (h : Spectrum Q Δ)
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "A" => Grade.action s.geometry.conformal s.geometry.bounded (Δ+k)
local notation "L" => coefficient s.geometry.conformal m k

include h in
theorem proportional (W : Submodule ℝ (Space G₀ Δ)) (hW : W ≤ channel G₀ Δ m)
    {x y u v : Grade.level G₀ Δ (Δ+k)}
    (hx : x.val ∈ W) (hy : y.val ∈ W) (hn : x ≠ 0) (h₁ : TopPair A k x y)
    (hu : u.val ∈ channel G₀ Δ m) (hv : v.val ∈ channel G₀ Δ m) (h₂ : TopPair A k u v) :
    u.val ∈ W ∧ v.val ∈ W := by
  have hc : L x.val y.val ≠ 0 := fun hz =>
    hn (zero_of_coefficient s h h₁ (hW hx) (hW hy) hz).1
  let c := L u.val v.val / L x.val y.val
  let r := c.re • x - c.im • y
  let t := c.re • y + c.im • x
  have hr : r.val ∈ W := W.sub_mem (W.smul_mem _ hx) (W.smul_mem _ hy)
  have ht : t.val ∈ W := W.add_mem (W.smul_mem _ hy) (W.smul_mem _ hx)
  have he : TopPair A k (u-r) (v-t) := by
    constructor <;> simp only [r,t,map_add,map_sub,map_smul,h₁.left,h₁.right,
      h₂.left,h₂.right] <;> module
  have hz : L (u-r).val (v-t).val = 0 := by
    change L (u.val-r.val) (v.val-t.val) = 0
    rw [coefficient_sub]
    change L u.val v.val - L (c.re • x.val - c.im • y.val)
      (c.re • y.val + c.im • x.val) = 0
    rw [coefficient_scale,div_mul_cancel₀ _ hc,sub_self]
  obtain ⟨hu',hv'⟩ := zero_of_coefficient s h he
    ((channel G₀ Δ m).sub_mem hu (hW hr)) ((channel G₀ Δ m).sub_mem hv (hW ht)) hz
  exact ⟨(sub_eq_zero.mp hu').symm ▸ hr,(sub_eq_zero.mp hv').symm ▸ ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
