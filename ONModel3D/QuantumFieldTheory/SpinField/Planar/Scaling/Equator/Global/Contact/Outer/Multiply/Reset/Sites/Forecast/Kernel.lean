module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Information
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Digit

/-! Finite conditional columns give the forecasts on the actual digital rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open MeasureTheory Matrix UniqueCFT.Entropy
open Plane (block)
open Plane.Bridge (Config)
open Plane.Bridge.Bits (table)
open Recovery.Block.Variation (cell)
open Redraw (flag)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

private theorem sum_ring_fiber {X U : Type} [Fintype X] [Fintype U] [DecidableEq U]
    (f : X × U → ℝ) (u : U) :
    (∑ w ∈ Redraw.fiber Prod.snd u, f w) = ∑ x, f (x,u) := by
  simp [Redraw.fiber,Finset.sum_filter,Fintype.sum_prod_type]

open scoped MeasureTheory in
theorem kernel_forecast (μ : Measure Config) [IsFiniteMeasure μ]
    {X U : Type} [Fintype X] [Fintype U] [DecidableEq U]
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSingletonClass X] [MeasurableSingletonClass U]
    {q : Config → X × U} (hq : Measurable q) (f : X × U → ℝ) :
    μ[(f ∘ q) | MeasurableSpace.comap (Prod.snd ∘ q) inferInstance] =ᵐ[μ]
      fun σ => ∑ x, Clamp.kernel μ q (q σ).2 x * f (x,(q σ).2) := by
  have hm (u : U) : (∑ x, μ.real (cell q (x,u))) = μ.real (cell (Prod.snd ∘ q) u) := by
    simpa only [Clamp.weight,Clamp.row_joint μ q measurable_const] using
      Clamp.weight_joint (g := fun _ => ()) μ hq measurable_const u
  filter_upwards [Recovery.Relay.Label.finite_condExp (μ := μ) hq Prod.snd f] with σ hσ
  refine hσ.trans ?_
  rw [Redraw.mean,Redraw.mass,Redraw.weighted,sum_ring_fiber,sum_ring_fiber,hm,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul,Clamp.kernel,div_eq_mul_inv,← mul_assoc,mul_comm (μ.real (cell _ _))⁻¹]

variable (ν : ProbabilityMeasure Config) {A B P Q : Finset Sweep.Site}
    {I J : Type} [DecidableEq I] [DecidableEq J]

open scoped MeasureTheory in
theorem kernel_label_forecast (k : ℕ) (a : Entry.Head A P k → I) (i : I) :
    ν.toMeasure[(fun σ => flag i (a (Entry.head A P k σ))) | table (block k (P \ A))] =ᵐ[ν.toMeasure]
      fun σ => Clamp.mass (Clamp.kernel ν.toMeasure (Entry.head A P k) (Entry.rim A P k σ))
        (fun x => a (x,Entry.rim A P k σ)) i := by
  rw [← Entry.rim_comap]
  filter_upwards [kernel_forecast ν.toMeasure (Entry.measurable_head A P k) (flag i ∘ a)] with σ hσ
  refine hσ.trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : a (x,Entry.rim A P k σ) = i <;> simp [Entry.head,flag,h]

theorem kernel_label_unit (k : ℕ) (a : Entry.Head A P k → I) (u : Entry.Rim A P k) (i : I) :
    let α := Clamp.mass (Clamp.kernel ν.toMeasure (Entry.head A P k) u) (fun x => a (x,u)) i
    0 ≤ α ∧ α ≤ 1 := by
  refine ⟨Clamp.mass_nonneg (kernel_head_nonneg ν k u) _ _,?_⟩
  refine (Finset.sum_le_sum (fun x _ => ?_)).trans (kernel_head_total ν k u)
  split_ifs <;> simp [kernel_head_nonneg ν k u]

open scoped MeasureTheory in
theorem labelMass_left_forecast (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q)
    (R : Finset Sweep.Site) (k : ℕ) (a : Entry.Head A P k → I) (i : I) :
    ν.toMeasure[(fun σ => flag i (a (Entry.head A P k σ))) | table (block k (P \ A))] =ᵐ[ν.toMeasure]
      fun σ => labelMass (Label.left (siteTable ν ha hb hd R k)) a (Entry.rim A P k σ) i := by
  filter_upwards [kernel_label_forecast ν k a i] with σ hσ
  rw [hσ,labelMass,show conditional (Label.left (siteTable ν ha hb hd R k)) (Entry.rim A P k σ) =
    Clamp.kernel ν.toMeasure (Entry.head A P k) (Entry.rim A P k σ) from
    funext (conditional_site_left ν ha hb hd R k _)]

open scoped MeasureTheory in
theorem labelMass_right_forecast (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q)
    (R : Finset Sweep.Site) (k : ℕ) (b : Entry.Head B Q k → J) (j : J) :
    ν.toMeasure[(fun σ => flag j (b (Entry.head B Q k σ))) | table (block k (Q \ B))] =ᵐ[ν.toMeasure]
      fun σ => labelMass (Label.right (siteTable ν ha hb hd R k)) b (Entry.rim B Q k σ) j := by
  filter_upwards [kernel_label_forecast ν k b j] with σ hσ
  rw [hσ,labelMass,show conditional (Label.right (siteTable ν ha hb hd R k)) (Entry.rim B Q k σ) =
    Clamp.kernel ν.toMeasure (Entry.head B Q k) (Entry.rim B Q k σ) from
    funext (conditional_site_right ν ha hb hd R k _)]

theorem labelMass_left_unit (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q)
    (R : Finset Sweep.Site) (k : ℕ) (a : Entry.Head A P k → I) (u : Entry.Rim A P k) (i : I) :
    let α := labelMass (Label.left (siteTable ν ha hb hd R k)) a u i
    0 ≤ α ∧ α ≤ 1 := by
  simp only [labelMass,show conditional (Label.left (siteTable ν ha hb hd R k)) u =
    Clamp.kernel ν.toMeasure (Entry.head A P k) u from funext (conditional_site_left ν ha hb hd R k u)]
  exact kernel_label_unit ν k a u i

theorem labelMass_right_unit (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q)
    (R : Finset Sweep.Site) (k : ℕ) (b : Entry.Head B Q k → J) (v : Entry.Rim B Q k) (j : J) :
    let β := labelMass (Label.right (siteTable ν ha hb hd R k)) b v j
    0 ≤ β ∧ β ≤ 1 := by
  simp only [labelMass,show conditional (Label.right (siteTable ν ha hb hd R k)) v =
    Clamp.kernel ν.toMeasure (Entry.head B Q k) v from funext (conditional_site_right ν ha hb hd R k v)]
  exact kernel_label_unit ν k b v j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
