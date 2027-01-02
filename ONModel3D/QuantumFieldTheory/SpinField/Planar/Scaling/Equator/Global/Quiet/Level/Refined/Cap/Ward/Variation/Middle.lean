module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Scale
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Vary the two translations linearly in an odd coordinate and leave
the remaining scaling even. Its value at zero is the half-radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation

open Critical Filter Set
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (axis)
open Selection.Letter.Packet.Field
open Plane.Vertex (unit)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (UnitRadius Regular flow flow_mul flow_symm flow_contract
  raised lowered raised_lift lift_raw shrink_raw transverse_bound flow_lift S_deriv
  lift_shrink shrink_mul dense_lift)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a m k t : ℝ} {l : Spacing}
    (s : Radial.System Q Δ) (j : Plane.Vertex.Joint Q)
local notation "E" => space Q Δ
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "L₀" => 𝓝[≠] (0:ℝ)

open Shift (transport)
variable {σ d : ℝ} {τ : ℝ → ℝ}

def radius (l : Spacing) := l.val*(1/2*l.val)

theorem regular (hl : Regular l.val) : Regular (radius l) :=
  regular_mul hl ((show UnitRadius (1/2:ℝ) by constructor <;> norm_num).mul hl.radius)

def middle (σ : ℝ) (τ : ℝ → ℝ) (t : ℝ) := (1-σ*τ t^2)/2

theorem middle_zero (σ : ℝ) (h₀ : τ 0 = 0) : middle σ τ 0 = 1/2 := by
  simp [middle,h₀]

theorem middle_even (σ : ℝ) (he : ∀ t, τ (-t) = -τ t) (t : ℝ) :
    middle σ τ (-t) = middle σ τ t := by rw [middle,middle,he,neg_sq]

theorem middle_near (σ : ℝ) (h₀ : τ 0 = 0) (hd : HasDerivAt τ d 0) :
    Tendsto (middle σ τ) (𝓝 0) (𝓝 (1/2)) := by
  rw [← middle_zero σ h₀]
  exact (((continuousAt_const.sub (continuousAt_const.mul
    (hd.continuousAt.pow 2))).div_const _).tendsto)

theorem middle_small (σ : ℝ) (h₀ : τ 0 = 0) (hd : HasDerivAt τ d 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), UnitRadius (middle σ τ t) := by
  have hi : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  exact ((middle_near σ h₀ hd).eventually (isOpen_Ioo.eventually_mem hi)).mono
    fun _ ht => ⟨ht.1,ht.2.le⟩

def side (l : Spacing) (i : Fin 3) (a : ℝ) (τ : ℝ → ℝ) (t : ℝ) :=
  transport s j ((a*τ t) • axis i) l unit

theorem side_deriv (hl : Regular l.val) (i : Fin 3) (a : ℝ)
    (h₀ : τ 0 = 0) (hd : HasDerivAt τ d 0) (v : E) :
    HasDerivAt (fun t => side s j l i a τ t v)
      (((a*d) • raised K₁ Δ hl.radius i) v) 0 :=
  (Shift.velocity s j hl i v).scomp_of_eq 0 (hd.const_mul a) (by rw [h₀,mul_zero])

theorem side_zero (hl : Regular l.val) (i : Fin 3) (a : ℝ) (h₀ : τ 0 = 0) (v : E) :
    (side s j l i a τ 0).adjoint v = flow K₁ Δ l.val v := by
  rw [side,h₀,mul_zero,zero_smul,adjoint_zero s j hl.radius]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end
