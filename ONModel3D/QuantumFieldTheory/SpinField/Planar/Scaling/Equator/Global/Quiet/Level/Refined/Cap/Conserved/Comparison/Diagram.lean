module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Negative
import Mathlib.Tactic.Ring

/-! The two weak divergences pass through the common magnetic profile
without requiring pointwise bounds on its individual entries. -/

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

def diagram (K : Kernel 2) (Δ d : ℝ) (T : Family (Table ι)) (H : Family (Table κ))
    (v : Space (magneticExtension K) Δ) (r : Spacing) : Diagram :=
  fun i j k l => common (magneticExtension K) Δ d r (T i j) (H k l) v

theorem testable (hl : MagneticLaw μ K Δ) (ha : ∀ i j, (T i j).valid)
    (hb : ∀ i j, (H i j).valid) (d : ℝ) (v : Space G₀ Δ) :
    ∀ᶠ r in atBot, Testable (diagram K Δ d T H v r) := by
  filter_upwards [eventually_le_atBot (⟨1/32, by norm_num⟩ : Spacing)] with r hr
  exact fun i j k l _ hα hs =>
    (common_integrable hl (ha i j) (hb k l) (r := r) hr hα hs d v).congr
      (.of_forall fun _ => mul_comm _ _)

theorem left_weak (hl : MagneticLaw μ K Δ) (hd : 3 ≤ d) (hp : 2*d+3 < p)
    (ha : ∀ i j, Packet (T i j) G₀ Δ p 3 (U i j))
    (hb : ∀ i j, (H i j).valid) (hc : Packet C G₀ Δ p d v)
    (hu : WeakDivergence G₀ Δ U) : Weak atBot (diagram K Δ d T H v) := by
  intro g hs j k l
  refine active hl hd hp (T := fun i => T i j) (w := fun i => U i j)
    (a := fun i => ⇑(wardPartial ℝ i g)) (fun i => ha i j) (hb k l) hc
    (fun i => (wardPartial ℝ i g).continuous) (fun i => (partial_support g i).trans hs) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (⟨1/32,by norm_num⟩ : Spacing)] with r hr
  simp only [mul_assoc,← Finset.mul_sum,integral_const_mul,
    Table.weak_finite hl (hb k l) hc.valid (r := r) hr hu g hs j,mul_zero]

theorem right_weak (hl : MagneticLaw μ K Δ) (hd : 3 ≤ d) (hp : 2*d+3 < p)
    (ha : ∀ i j, (T i j).valid)
    (hb : ∀ i j, Packet (H i j) G₀ Δ p d (V i j))
    (hc : Packet C G₀ Δ p d v) (hv : Lowest v)
    (hV : WeakDivergence G₀ Δ V) :
    Weak atBot (fun r => exchange (diagram K Δ d T H v r)) := by
  intro g hs j k l
  exact passive hl hd hp (T := fun i => H i j) (w := fun i => V i j)
    (a := fun i => ⇑(wardPartial ℝ i g)) (ha k l) (fun i => hb i j) hc hv
    (fun i => (wardPartial ℝ i g).continuous) (fun i => (partial_support g i).trans hs)
    (fun hr => Table.weak_finite_neg hl (ha k l) hc.valid hr hV g hs j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison
end
