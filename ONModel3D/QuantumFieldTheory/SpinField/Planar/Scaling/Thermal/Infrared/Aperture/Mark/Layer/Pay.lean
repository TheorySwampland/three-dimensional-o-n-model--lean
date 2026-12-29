module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Pay

/-! Regroup the residual responses into a leg, a ring and two
axial pads, retaining the same three scalar coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Bridge.Chain
open Relative.Weak
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Threshold (axial boxDensity)
open Qualification (amplitude)
open NearLeg (width)
open scoped ENNReal Classical




open Adaptive (source_plain lapse odd_lapse spaced_perm weakPrice weakPrice_nonneg weakPrice_perm_le padUnit tupleCost)

open Adaptive (around ring axisStep)
open Relative (points block)
open Long.Cone.Calm (cellMax collide)
variable {Λ : Finset Site}


open Long.Cone.Calm (tupleFactor freeCount legCoef ringCoef padCoef)

theorem owed_split (θ : Length.Band) {ρ C C' ω R : ℝ} (hC : 0 < C) (hC' : 0 ≤ C')
    (hω : 0 ≤ ω) (hR : 0 < R) {r : ↥Λ → ℝ} (hr : 0 ≤ r) (h0 : (0:Site) ∈ Λ) (Ball : Finset ↥Λ)
    (u : ↥Λ) (m n ℓ j : ℕ) :
    ENNReal.ofReal (tupleFactor (XY.freeState θ) ρ C ω m ℓ j *
        owedBall θ ρ C' r h0 Ball u j (padUnit (XY.freeState θ) ρ j C) R m n) ≤
      ENNReal.ofReal (legCoef (XY.freeState θ) ρ C C' ω R m n ℓ j) *
          ∑ x ∈ Ball, ENNReal.ofReal (response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u x) +
        ENNReal.ofReal (ringCoef (XY.freeState θ) ρ C ω R m n ℓ j) * ∑ x ∈ Ball, ∑ z ∈ ring Λ j x,
          ENNReal.ofReal (pairResponse (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u z x) +
        ENNReal.ofReal (padCoef (XY.freeState θ) ρ C ω m n ℓ j) * (∑ y ∈ Ball, ∑ x ∈ Ball,
          ENNReal.ofReal (pairResponse (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u
            (retract h0 (y.val + axisStep j)) x) +
          ∑ y ∈ Ball, ∑ x ∈ Ball, ENNReal.ofReal (pairResponse (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u
            (retract h0 (y.val - axisStep j)) x)) := by
  set G := freeGraph (Length.Newton.Contact.nonneg θ) Λ
  set S₁ := ∑ x ∈ Ball, response G r u x
  set S₂ := ∑ x ∈ Ball, ∑ z ∈ ring Λ j x, pairResponse G r u z x
  set Sp := ∑ y ∈ Ball, ∑ x ∈ Ball, pairResponse G r u (retract h0 (y.val + axisStep j)) x
  set Sm := ∑ y ∈ Ball, ∑ x ∈ Ball, pairResponse G r u (retract h0 (y.val - axisStep j)) x
  have h1 : 0 ≤ S₁ := Finset.sum_nonneg fun x _ => response_nonneg ..
  have h2 : 0 ≤ S₂ := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
    pairResponse_nonneg _ hr _ _ _
  have hp : 0 ≤ Sp := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ =>
    pairResponse_nonneg _ hr _ _ _
  have hm : 0 ≤ Sm := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ =>
    pairResponse_nonneg _ hr _ _ _
  have hT : 0 ≤ tupleFactor (XY.freeState θ) ρ C ω m ℓ j :=
    mul_nonneg (pow_nonneg hω _) (mul_nonneg (div_nonneg (by positivity)
      ((Length.Return.Active.band θ).axial_nonneg _)) (tupleCost_nonneg θ ρ _ _ _ hC))
  have hV := padUnit_pos θ ρ j hC
  have hF : 0 ≤ freeCount m n := by unfold freeCount; positivity
  have hw := ((Length.Return.Active.band θ).width_pos ρ j).le
  have hb : 0 ≤ boxDensity (XY.freeState θ) (2^j) := ((Length.Return.Active.band θ).A_pos (by positivity)).le
  have ha := (Length.Return.Active.band θ).axial_nonneg (2^j)
  have hnear : ∑ x ∈ Ball, nearPrice θ ρ C' r u j R x =
      4 * axial (XY.freeState θ) (2^j) / R * S₂ + 4 * C' * width (XY.freeState θ) ρ j * ((2:ℝ)^j)^3 * boxDensity (XY.freeState θ) (2^j) / R * S₁ := by
    have hx (x : ↥Λ) : nearPrice θ ρ C' r u j R x =
        4 * axial (XY.freeState θ) (2^j) / R * ∑ z ∈ ring Λ j x, pairResponse G r u z x +
          4 * C' * width (XY.freeState θ) ρ j * ((2:ℝ)^j)^3 * boxDensity (XY.freeState θ) (2^j) / R * response G r u x := by
      unfold nearPrice; ring
    rw [Finset.sum_congr rfl fun x _ => hx x,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hpad : ∑ y ∈ Ball, ∑ x ∈ Ball, (pairResponse G r u (retract h0 (y.val + axisStep j)) x +
      pairResponse G r u (retract h0 (y.val - axisStep j)) x) = Sp + Sm := by
    simp only [Finset.sum_add_distrib,Sp,Sm]
  have he : tupleFactor (XY.freeState θ) ρ C ω m ℓ j * owedBall θ ρ C' r h0 Ball u j (padUnit (XY.freeState θ) ρ j C) R m n =
      legCoef (XY.freeState θ) ρ C C' ω R m n ℓ j * S₁ + ringCoef (XY.freeState θ) ρ C ω R m n ℓ j * S₂ +
        padCoef (XY.freeState θ) ρ C ω m n ℓ j * (Sp + Sm) := by
    unfold owedBall legCoef ringCoef padCoef freeCount
    rw [hnear,hpad]
    ring
  have hl : 0 ≤ legCoef (XY.freeState θ) ρ C C' ω R m n ℓ j := by unfold legCoef; positivity
  have hrg : 0 ≤ ringCoef (XY.freeState θ) ρ C ω R m n ℓ j := by unfold ringCoef; positivity
  have hpd : 0 ≤ padCoef (XY.freeState θ) ρ C ω m n ℓ j := by unfold padCoef; positivity
  rw [he]
  refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)) ?_)
  · rw [ENNReal.ofReal_mul hl,ENNReal.ofReal_sum_of_nonneg fun x _ => response_nonneg ..]
  · rw [ENNReal.ofReal_mul hrg,ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
      pairResponse_nonneg _ hr _ _ _]
    simp only [ENNReal.ofReal_sum_of_nonneg fun z _ => pairResponse_nonneg G hr u z _]
    exact le_rfl
  · rw [ENNReal.ofReal_mul hpd,ENNReal.ofReal_add hp hm,
      ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.sum_nonneg fun x _ => pairResponse_nonneg _ hr _ _ _,
      ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.sum_nonneg fun x _ => pairResponse_nonneg _ hr _ _ _]
    simp only [ENNReal.ofReal_sum_of_nonneg fun x _ => pairResponse_nonneg G hr u _ x]
    exact le_rfl
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer
end
