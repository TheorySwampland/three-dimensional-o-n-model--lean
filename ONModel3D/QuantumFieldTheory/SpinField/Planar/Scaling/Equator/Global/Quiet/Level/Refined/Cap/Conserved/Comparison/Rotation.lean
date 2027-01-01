module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Diagram

/-! A vanishing rigid action of the passive primary annihilates the
rotation moment of the active stress on the same shrinking tables. -/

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

open Stress (Tensor)
open Stress.Multiple.Expansion.Window.Table (ringRegion finite)
open Stress.Insertion.Radial.Mirror (WeakDivergence RigidZero)
open Stress.Collision (Diagram Weak Small Testable exchange torque)
variable {T : Family (Table ι)} {H : Family (Table κ)} {U V : Family (Space (magneticExtension K) Δ)}

def torqueTest (R : Tensor) (g : RealTest) (k : Fin 3 × Fin 3) (x : Point 2) :=
  R.mulVec x k.2 * wardPartial ℝ k.1 g x

theorem test_continuous (R : Tensor) (g : RealTest) (k : Fin 3 × Fin 3) :
    Continuous (torqueTest R g k) :=
  ((continuous_apply k.2).comp (continuous_const.matrix_mulVec continuous_id)).mul
    (wardPartial ℝ k.1 g).continuous

theorem test_support (R : Tensor) {g : RealTest}
    (hs : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion) (k : Fin 3 × Fin 3) :
    tsupport (torqueTest R g k) ⊆ ringRegion :=
  (tsupport_mul_subset_right (f := fun x => R.mulVec x k.2)
    (g := ⇑(wardPartial ℝ k.1 g))).trans (hs k.1)

theorem passive_torque (hl : MagneticLaw μ K Δ) (hd : 3 ≤ d) (hp : 2*d+3 < p)
    (ha : ∀ i j, (T i j).valid)
    (hb : ∀ i j, Packet (H i j) G₀ Δ p d (V i j))
    (hc : Packet C G₀ Δ p d v) (hv : Lowest v)
    (hV : RigidZero G₀ Δ V)
    (g : RealTest) (hg : HasCompactSupport ⇑g)
    (hs : ∀ i, tsupport ⇑(wardPartial ℝ i g) ⊆ ringRegion)
    (R : Tensor) (hR : R.transpose = -R) (k l : Fin 3) :
    Stress.Collision.Small atBot (fun r => torque (exchange (diagram K Δ d T H v r)) g R k l) := by
  have hh := passive hl hd hp (T := fun i : Fin 3 × Fin 3 => H i.1 i.2)
    (w := fun i => V i.1 i.2) (a := torqueTest R g) (ha k l)
    (fun i => hb i.1 i.2) hc hv (test_continuous R g) (test_support R hs) (by
      intro r hr
      simpa only [Fintype.sum_prod_type,torqueTest,Pi.zero_apply,add_zero,mul_assoc] using
        Table.rigid_finite_neg hl (ha k l) hc.valid hr hV g hg hs R hR 0)
  simpa only [Stress.Collision.Small,torque,diagram,exchange,torqueTest,Fintype.sum_prod_type,mul_assoc] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison
end
