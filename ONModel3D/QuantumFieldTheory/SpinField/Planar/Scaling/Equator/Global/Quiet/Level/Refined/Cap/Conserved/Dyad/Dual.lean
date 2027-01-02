module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Dyad.Centered
import Mathlib.Tactic.Ring

/-! Normalize the differentiated exterior pair by its Kelvin weight and separate the two real components. The resulting exterior observations are smooth radial vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Multiple.Expansion (outerState outerState_pair)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ray (jet)
open Pulse (shift_zero shift_smooth label)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {m i : Fin 2}
    {k : ℕ} {x y z : Config 2 2} {p : Point 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def select (b : Bool) (z : H × H) := if b then z.2 else z.1

def component (b : Bool) (z : ℂ) := if b then z.im else z.re

theorem component_read (b : Bool) (z : H × H) (w : H) :
    component b (Ray.read z.1 z.2 w) = ⟪select b z,w⟫ := by
  cases b
  · exact Ray.read_re _ _ _
  exact Ray.read_im _ _ _

theorem component_mul (b : Bool) (t : ℝ) (z : ℂ) :
    component b ((t:ℂ) * z) = t * component b z := by
  cases b <;> simp [component]

theorem component_neg (b : Bool) (z : ℂ) : component b (-z) = -component b z := by
  cases b <;> simp [component]

def dual (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (m : Fin 2) (k : ℕ) (b : Bool)
    (z : Config 2 2) :=
  (Stress.Insertion.Radial.size Δ z)⁻¹ • select b (total k (externalPair G Δ m) (inversion ∘ z))

include hc in
theorem dual_smooth (m : Fin 2) (k : ℕ) (b : Bool) (hz : Good z) :
    ContDiffAt ℝ ∞ (dual G Δ m k b) z := by
  have hs := (scale_smooth hz Δ Finset.univ).inv (size_pos Δ hz).ne'
  have ht := (total_smooth k (outside_smooth hc m (outside hz))).comp z
    (inversion_smooth hz.2.1)
  cases b
  · exact hs.smul ht.fst
  exact hs.smul ht.snd

def response (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (m : Fin 2) (k : ℕ) (b : Bool)
    (x : Config 2 2) := select b (total k (inside G Δ m) x)

variable (hw : Pulse.Identity G k m) (hk : Odd k) (hr : Centered G Δ)
include hc hb hw hk hr

theorem weak (ht : UnitRadius t) (hx : Good x) (hz : Good z) (b : Bool) :
    ⟪inside G Δ m z,flow G Δ t (response G Δ m k b x)⟫ =
      -(t^k) * ⟪dual G Δ m k b z,flow G Δ t (rest (inside G Δ m x))⟫ := by
  have he := balance hc hb hw ht hx (outside hz)
  rw [← rest_read hr m (outside hz) hk _ ht hc,external_inner,map_smul,
    ← Complex.ofReal_pow] at he
  have hs := congrArg (component b) he
  rw [component_read,component_neg,component_mul,component_read,real_inner_smul_right,
    ← flow_symm hc hb ht,real_inner_comm (inside G Δ m z)] at hs
  apply mul_left_cancel₀ (size_pos Δ hz).ne'
  rw [response,hs,dual,real_inner_smul_left,mul_left_comm (Stress.Insertion.Radial.size Δ z),mul_inv_cancel_left₀
    (size_pos Δ hz).ne',neg_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad
end
