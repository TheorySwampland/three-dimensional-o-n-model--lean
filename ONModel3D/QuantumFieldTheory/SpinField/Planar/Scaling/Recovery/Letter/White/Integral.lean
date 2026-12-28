module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Error.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Error.Integral

/-! # Average the cell projection error over pins and Gaussian reports -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

open Matrix ProbabilityTheory Posterior Pulse
open StatisticalMechanics.LayerBridge.Exterior (read)
open StatisticalMechanics.FixedCenter.Five
open Posterior.Precision
local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {J : Type} [Fintype J] {G : J × Fin 2 → Observable}
    {I : Type} [Fintype I] (C : I → Finset Site) (A : Finset I)


private theorem price_loss (k : ℕ) (μ : Grid.Law)
    {X : Row C A × Fin 2 → Observable} {Z : I × Fin 2 → Observable}
    (hG : ∀ i, Continuous (G i)) (hX : ∀ p, Continuous (X p)) (hZ : ∀ i, Continuous (Z i))
    (mask : I → J → Bool) :
    let R := fun i => reveal G (Cost.select (mask i)) 0
    (∑ p, price μ G (X p)) -
      (∑ i, price μ G (Pulse.White.project (matrix C A) X i)) ≤
      4 * (∑ p : Row C A × Fin 2, Cost.change μ G (X p) (mask p.1.1.val)) +
      4 * (∑ p : Row C A × Fin 2,
        price μ (R p.1.1.val) (X p - Z (p.1.1.val,p.2))) +
      24 / (k : ℝ) * (∑ p : Row C A × Fin 2,
        price μ (R p.1.1.val) (Z (p.1.1.val,p.2))) := by
  intro R
  let U := matrix C A
  let K := Row C A × Fin 2
  have hm := fun i => (hG i).measurable
  have hr (i : I) (u) : Measurable (R i u) := Cost.masked_measurable hm _ _
  refine Pulse.Error.average (μ.toMeasure.prod (Heat.noise (J × Fin 2))) (24 / (k : ℝ))
    (fun p y => shiftMean μ G (X p) y ^ 2)
    (fun i y => shiftMean μ G (Pulse.White.project U X i) y ^ 2)
    (fun (p : K) y => (Precision.mean μ G (X p) y -
      Precision.mean μ (R p.1.1.val) (X p) y) ^ 2)
    (fun (p : K) y => shiftMean μ (R p.1.1.val) (X p - Z (p.1.1.val,p.2)) y ^ 2)
    (fun (p : K) y => shiftMean μ (R p.1.1.val) (Z (p.1.1.val,p.2)) y ^ 2)
    (fun p => Pulse.White.integrable_shift μ hm (hX p))
    (fun i => Pulse.White.integrable_shift μ hm (Pulse.White.continuous_project U hX i))
    (fun p => Pulse.Error.change_inner μ hm (hX p) _)
    (fun p => Pulse.White.integrable_shift μ (hr _) ((hX p).sub (hZ _)))
    (fun p => Pulse.White.integrable_shift μ (hr _) (hZ _)) ?_
  intro y
  have hs (p : K) : shiftMean μ (R p.1.1.val) (X p - Z (p.1.1.val,p.2)) y =
      shiftMean μ (R p.1.1.val) (X p) y -
        shiftMean μ (R p.1.1.val) (Z (p.1.1.val,p.2)) y :=
    Pulse.Error.shift_sub μ (hr _) (hX p) (hZ _) y
  have ht (p : K) : Precision.mean μ G (X p) y - Precision.mean μ (R p.1.1.val) (X p) y =
      shiftMean μ G (X p) y - shiftMean μ (R p.1.1.val) (X p) y :=
    Pulse.Error.shift_change μ G _ _ y
  simp_rw [Pulse.White.shift_project μ hm U hX y,hs,ht]
  exact loss_le C A k
    (fun p => shiftMean μ G (X p) y)
    (fun p => shiftMean μ (R p.1.1.val) (X p) y)
    (fun i => shiftMean μ (R i.1) (Z i) y)

theorem integrated_loss (k : ℕ) (μ : Grid.Law) (S : Finset Site)
    {X : Row C A × Fin 2 → Observable} {Z : I × Fin 2 → Observable}
    (hG : ∀ i, Continuous (G i)) (hX : ∀ p, Continuous (X p)) (hZ : ∀ i, Continuous (Z i))
    (mask : I → J → Bool) :
    let R := fun i => reveal G (Cost.select (mask i)) 0
    difference μ S G X (matrix C A) ≤
      4 * (∑ p : Row C A × Fin 2, ∫ e,
        Cost.change (Far.prior μ S e) G (X p) (mask p.1.1.val) ∂μ.toMeasure.map (read S)) +
      4 * (∑ p : Row C A × Fin 2,
        gain μ (read S) (R p.1.1.val) (X p - Z (p.1.1.val,p.2))) +
      24 / (k : ℝ) * (∑ p : Row C A × Fin 2,
        gain μ (read S) (R p.1.1.val) (Z (p.1.1.val,p.2))) := by
  intro R
  let U := matrix C A
  let K := Row C A × Fin 2
  let ρ := μ.toMeasure.map (read S)
  let κ := condDistrib id (read S) μ.toMeasure
  have hm := fun i => (hG i).measurable
  have hr (i : I) (u) : Measurable (R i u) := Cost.masked_measurable hm _ _
  exact Pulse.Error.average ρ (24 / (k : ℝ))
    (fun p e => price (Far.prior μ S e) G (X p))
    (fun i e => price (Far.prior μ S e) G (Pulse.White.project U X i))
    (fun (p : K) e => Cost.change (Far.prior μ S e) G (X p) (mask p.1.1.val))
    (fun (p : K) e => price (Far.prior μ S e) (R p.1.1.val) (X p - Z (p.1.1.val,p.2)))
    (fun (p : K) e => price (Far.prior μ S e) (R p.1.1.val) (Z (p.1.1.val,p.2)))
    (fun p => integrable_price ρ κ hm (hX p))
    (fun i => integrable_price ρ κ hm (Pulse.White.continuous_project U hX i))
    (fun p => Pulse.Error.change_outer μ S hm (hX p) _)
    (fun p => integrable_price ρ κ (hr _) ((hX p).sub (hZ _)))
    (fun p => integrable_price ρ κ (hr _) (hZ _))
    (fun e => price_loss C A k (Far.prior μ S e) hG hX hZ mask)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
