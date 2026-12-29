module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! Recover the interior of a physical log weight from a vector
with matching single-site differences. The precision and all moment
bounds are independent of the sensor radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Filter MeasureTheory NonGaussian Reference
open Critical.Cut (box_subset)
open Meet.Reading (project positive Hilbert)
open Meet.Taylor (table)
open Real (log exp)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open scoped Classical

theorem weight {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ κ : ℝ, ∀ hκ : 0 < κ, ∀ k : ℕ, 0 < k → ∀ a : ℕ,
    ∀ D > (0:ℝ), ∀ r > (0:ℝ), ∃ B > (0:ℝ), ∃ b : ℕ, ∃ M > (0:ℝ), ∃ d > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} (hp : Lower p κ) {o : Site} {L m n : ℕ} (P : Sensor A o L)
      (_ : ∀ j (v : Word A j), P.mass ν v = entries p (box j) v) (_ : 3*m ≤ 2*n) (_ : 4 ≤ n)
      (F : Word A n → ℝ) (X : Hilbert p),
      (∀ j ≥ 4, P.Small j (domain j) δ) →
      (table p (positive hp hκ) (box n)).mean (fun y => |F y|^(2*k)) ≤ D*(1+(n:ℝ))^a →
      (∀ i ∈ box m, supplies p i X) →
      Integrable (fun z => |X z - F ((box n).restrict z)|^k) p.toMeasure →
      (∫ z, |X z - F ((box n).restrict z)|^k ∂p.toMeasure) ≤ D*exp (-(r*n)) →
      (table p (positive hp hκ) (box n \ box m)).mean
        (fun z => |boundary p (box n) (box m) F z|^(2*k)) ≤ B*(1+(n:ℝ))^b ∧
      (table p (positive hp hκ) (box n)).mean (fun y =>
        |log (entries p (box n) y) - F y -
          boundary p (box n) (box m) F (project sdiff_subset y)|^k) ≤ M*exp (-(d*n)) := by
  obtain ⟨δ,C,c,hδ,hC,hc,hsep⟩ := physical_discrepancy hν Current.bounded_twist
  obtain ⟨η,hη,hw⟩ := local_weight hν
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro κ hκ k hk a D hD r hr
  obtain ⟨B,hB,b,M,hM,d,hd,h⟩ := hw κ hκ k hk a (D+D) (add_pos hD hD) r hr
  refine ⟨B,hB,b,M,hM,d,hd,?_⟩
  intro A _ _ _ p hp o L m n P ha hmn hn F X hs hF hX hi he
  let _ : Nonempty A := (P.read (Stress.Fixed.exterior 0) 0).nonempty
  obtain ⟨U,hU,_⟩ := inside_limit hκ hp m hC hc
    (fun {_ _} h₁ h₂ h₃ => hsep P ha h₁ h₃
      (fun i hi => (hs _ h₂ i hi).trans (min_le_left _ _)))
  have hf := supplies_fixed (positive hp hκ) hU hX
  obtain ⟨G,hG⟩ := excise hκ hp (box m) (U-X) hf
  have hD' : D < D+D := lt_add_of_pos_right D hD
  have hE := he.trans_lt (mul_lt_mul_of_pos_right hD' (Real.exp_pos _))
  obtain ⟨N,hN,he'⟩ := ((eventually_ge_atTop n).and (stage_transfer hκ hp hU G hG F hi hE)).exists
  obtain ⟨g,hg⟩ := he' hN
  exact h hp P ha hmn hN F g (fun i hi => (hs n hn i hi).trans (min_le_right _ _))
    (hF.trans (mul_le_mul_of_nonneg_right hD'.le (by positivity))) hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
