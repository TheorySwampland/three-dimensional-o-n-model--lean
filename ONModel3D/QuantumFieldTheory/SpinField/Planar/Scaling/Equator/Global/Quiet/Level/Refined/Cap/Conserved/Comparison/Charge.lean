module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Velocity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Differentiate the test inside the cutoff and pass the angular Ward
action to the prescribed pair of equal-energy primary states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension wardPartial wardPartial_apply)
open Stress.Insertion.Radial (Space Eigen Band Lowest BoundedOrbit flow)
open Stress.Multiple.Expansion.Window
open Stress.Visible.Spin (Family)
open scoped Topology InnerProductSpace

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {K : Kernel 2} {μ : FieldLaw 2} {Δ p d : ℝ}
    {A : Table ι} {B : Table κ} {C : Table τ} {r : Spacing}
    {x y : Point 2}
local notation "G₀" => magneticExtension K
variable {u v : Space (magneticExtension K) Δ}

open Stress.Insertion.Radial (Primary angularVelocity magnify)
open Stress.Insertion.Radial.Mirror (values active_entry evaluate_eq)
open Stress.WardFlux.Single (LocalLaw localCharge current)
open Stress.Collision (turn turn_skew)
open Stress.Multiple.Expansion.Window.Table (ringRegion sources finite)
open StressTensor.IsingIII.WardCharge (action)
variable {i j : Fin 3} {g : RealTest}
    {U : Family (Primary (magneticExtension K) Δ 3)}
local notation "physicalKernel" => Stress.Insertion.Radial.Mirror.active G₀ Δ (values U)

theorem charge (hl : MagneticLaw μ K Δ) (hU : LocalLaw physicalKernel K Δ)
    (ha : A.valid) (hb : B.valid) (hr : r.val ≤ 1/32) (hg : HasCompactSupport ⇑g)
    (hs : ∀ k, tsupport ⇑(wardPartial ℝ k g) ⊆ ringRegion)
    (hne : ∀ x, radius x < 1/8 → g x = 1) (hfa : ∀ x, 1/4 < radius x → g x = 0)
    (i j : Fin 3) :
    (∫ x, ∑ k : Fin 3 × Fin 3, torqueTest (turn i j) g k x *
      finite G₀ Δ r (U k.1 k.2).val A B x 0) =
      ∫ φ, ((A.approx Δ r 0).angle i j).value φ *
        ((B.approx Δ r 0).invert Δ).value φ ∂μ.toMeasure := by
  rw [← variation hl ha hb hr hne hfa]
  refine (Table.integral_sum_finite hl ha hb hr (torqueTest (turn i j) g)
    (fun k => (U k.1 k.2).val) (test_continuous _ _) (test_support _ hs)).trans ?_
  refine Finset.sum_congr rfl fun k _ => congrArg ((sources Δ r A B).coeff k * ·) ?_
  refine integral_congr_ae (.of_forall fun y => ?_)
  have ho := Table.sources_onRing ha hb Δ hr k
  by_cases hy : y ∈ ((sources Δ r A B).term k).region
  · exact congrArg (((sources Δ r A B).term k).weight y * ·) (rotate hl hU ho hy hg hs i j)
  have he : ((sources Δ r A B).term k).weight y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (Block.support_weight ho.compact h))
  dsimp only
  rw [he,zero_mul,zero_mul]

theorem active_torque (hl : MagneticLaw μ K Δ) (hU : LocalLaw physicalKernel K Δ)
    {T : Family (Table ι)} {H : Family (Table κ)} (hd : 3 ≤ d) (hp : 2*d+3 < p)
    (ha : ∀ a b, Packet (T a b) G₀ Δ p 3 (U a b).val)
    (hb : Packet (H 0 0) G₀ Δ p d u) (hc : Packet C G₀ Δ p d v)
    (hg : HasCompactSupport ⇑g) (hs : ∀ k, tsupport ⇑(wardPartial ℝ k g) ⊆ ringRegion)
    (hne : ∀ x, radius x < 1/8 → g x = 1) (hfa : ∀ x, 1/4 < radius x → g x = 0)
    (hij : i ≠ j) :
    Tendsto (fun r => Stress.Collision.torque (diagram K Δ d T H v r) g (turn i j) 0 0)
      atBot (𝓝 ⟪v,angularVelocity G₀ Δ i j u⟫_ℝ) := by
  have h := pair hb hc hl (by linarith only [hd,hp]) (by linarith only [hd,hp]) hij
  have ht := active hl hd hp (T := fun k : Fin 3 × Fin 3 => T k.1 k.2)
    (w := fun k => (U k.1 k.2).val) (a := torqueTest (turn i j) g)
    (fun k => ha k.1 k.2) hb.valid hc (test_continuous _ _) (test_support _ hs)
    (h.congr' (by
      filter_upwards [eventually_le_atBot (⟨1/32,by norm_num⟩ : Spacing)] with r hr
      rw [← charge hl hU hb.valid hc.valid (r := r) hr hg hs hne hfa,← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring))
  simpa only [Stress.Collision.torque,diagram,torqueTest,Fintype.sum_prod_type,mul_assoc] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison
end
