module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Projection

/-! The single-wall comparison for a fixed missing sign. Both sides
of the estimate keep the same missing-sign event. The global reflection
is removed by invariance of the two free Gibbs integrals separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open Arm (BondState connected)
open XY.Current (internalBonds mem_internal)
open Colour (Leg)
open LayerBridge.Twist (graphWeight)
open Stress.Fixed.Construction.WallGate (region mem_region)
open Stress.Fixed.Construction.WallGate.Angle (start stop)
open Arm.Uncolored (reflect turn)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open LayerBridge.Twist (Separates continuous_graphWeight)
open Stress.Fixed.Construction.WallGate (PinBound)
open Arm.Uncolored (even)

variable {A S U V Λ T : Finset Site} {J L : LatticeBond → ℝ} {F : SpinConfiguration 2 → ℝ}
  {C : ℝ}

def field (Λ : Finset Site) (J : LatticeBond → ℝ) :=
  graphWeight (start Λ) (stop Λ) (fun e => J e.val)

def mean (Λ : Finset Site) (J : LatticeBond → ℝ) (F : SpinConfiguration 2 → ℝ) :=
  LayerBridge.Twist.average (field Λ J) (fun a => F (Ring.Endpoint.spin Λ a))

theorem even_average (J : LatticeBond → ℝ) {G : (↥Λ → Circle) → ℝ} (hc : Continuous G) :
    LayerBridge.Twist.average (field Λ J) (even G) =
      2 * LayerBridge.Twist.average (field Λ J) G := by
  let W := field Λ J
  have hw : Continuous W := continuous_graphWeight _ _ _
  have hi : LayerBridge.Twist.average W (fun a => G a⁻¹) =
      LayerBridge.Twist.average W G := Arm.Uncolored.average_inv _ _ _ _
  have h₁ : Integrable (fun a => G a * W a) (XY.product ↥Λ) :=
    (hc.mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun a => G a⁻¹ * W a) (XY.product ↥Λ) :=
    ((hc.comp continuous_inv).mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)
  change LayerBridge.Twist.average W (even G) = 2 * LayerBridge.Twist.average W G
  rw [two_mul]
  conv_rhs => rhs; rw [← hi]
  simp only [LayerBridge.Twist.average, even, add_mul]
  rw [integral_add h₁ h₂, add_div]

theorem table_compare (hg : Layout A S U V) (ha : A.Nonempty) (hS : S ⊆ Λ)
    (hfront : Front Λ S U) (hJ : 0 ≤ J) (hl : ∀ e ∈ internalBonds S, L e = J e)
    (hsep : Separates (start Λ) (stop Λ) (fun e => J e.val) (fun e => L e.val)
      (region Λ S) (region Λ T)ᶜ (region Λ T))
    (hC : 0 ≤ C) (hpin : PinBound (field Λ L) (region Λ S) (region Λ T) C)
    (hc : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hw : DependsOn F ((S \ A : Finset Site) : Set Site)) (w : BondState A) (k : Leg) :
    mean Λ L (fun σ => portion J w k U V σ * F σ) ≤
      C ^ 2 * mean Λ J (fun σ => portion J w k U V σ * F σ) := by
  obtain ⟨q,z,hq⟩ := grouping (V := V) ha hg.near w k.1
  let H := test (Λ := Λ) J w k U V F
  have ht : Continuous H := continuous_test hJ hg.disjoint hc w _
  have hu : LayerBridge.Twist.average (field Λ L) (even H) ≤
      C ^ 2 * LayerBridge.Twist.average (field Λ J) (even H) :=
    (hq.isRecord (k := k) hg hS hJ hl hc hp hw).average_le (hfront.graph L) hsep hC hpin
  rw [even_average L ht, even_average J ht, mul_left_comm (C ^ 2)] at hu
  unfold mean field
  let G (σ : SpinConfiguration 2) := portion J w k U V σ * F σ
  rw [← read_average (Λ := Λ) (fun e => L e.val) k.1 G,
    ← read_average (Λ := Λ) (fun e => J e.val) k.1 G]
  exact le_of_mul_le_mul_left hu zero_lt_two

private theorem sum_mean {I : Type} [Fintype I] (Λ : Finset Site) (J : LatticeBond → ℝ)
    (F : I → SpinConfiguration 2 → ℝ) (hc : ∀ i, Continuous (F i)) :
    mean Λ J (fun σ => ∑ i, F i σ) = ∑ i, mean Λ J (F i) := by
  have hi (i) (_ : i ∈ (Finset.univ : Finset I)) :
      Integrable (fun a => F i (Ring.Endpoint.spin Λ a) * field Λ J a) (XY.product ↥Λ) :=
    (((hc i).comp (Ring.Endpoint.continuous_spin Λ)).mul
      (continuous_graphWeight _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [mean, LayerBridge.Twist.average, Finset.sum_mul]
  rw [integral_finsetSum _ hi, Finset.sum_div]

theorem compare {B K n : ℕ} {e : Bool}
    (hg : Layout (annulus B K n) S (gate B K n e) (gate B K n (!e)))
    (ha : (annulus B K n).Nonempty) (hS : S ⊆ Λ)
    (hfront : Front Λ S (gate B K n e)) (hJ : 0 ≤ J)
    (hl : ∀ f ∈ internalBonds S, L f = J f)
    (hsep : Separates (start Λ) (stop Λ) (fun f => J f.val) (fun f => L f.val)
      (region Λ S) (region Λ T)ᶜ (region Λ T))
    (hC : 0 ≤ C) (hpin : PinBound (field Λ L) (region Λ S) (region Λ T) C)
    (hc : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hw : DependsOn F ((S \ annulus B K n : Finset Site) : Set Site)) (j : Bool × Bool) :
    mean Λ L (fun σ => prediction J B K n j σ * F σ) ≤
      C ^ 2 * mean Λ J (fun σ => prediction J B K n j σ * F σ) := by
  let H (w : BondState (annulus B K n)) (σ : SpinConfiguration 2) :=
    portion J w (key j) (gate B K n e) (gate B K n (!e)) σ * F σ
  have hu (w) : Continuous (H w) := (continuous_portion hg.disjoint hJ _ _).mul hc
  have he : (fun σ => prediction J B K n j σ * F σ) = fun σ => ∑ w, H w σ := by
    funext σ
    rw [prediction_eq hJ B K n j e, Finset.sum_mul]
  rw [he, sum_mean Λ L H hu, sum_mean Λ J H hu, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => table_compare hg ha hS hfront hJ hl hsep hC hpin
    hc hp hw w (key j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
