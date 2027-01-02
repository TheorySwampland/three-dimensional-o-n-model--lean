module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square

/-! One mirror at twice the input radius controls the entire interval of mirrors in the power transfer to the next radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2
open Stress.Fixed Stress.Fixed.Construction
open Shell (mirror mirror_nonneg)
open Construction.Reverse (Test)
open Real (exp)

variable {ν : ProbabilityMeasure Ω} {P : FieldLaw 2}
    {T C B γ c D H α₀ η : ℝ} {a : Strip T} {p j k l m : ℕ} {X Y : Observable}

open Construction.Displacement (InBox mirror_antitone)

theorem ratio (hν : IsFreeBoundaryState betaChi ν) (hT : 0 < T) (hB : 0 ≤ B)
    (hs : 0 < k) (ht : 2*k ≤ l) (hr : T*(k:ℝ) ≤ 2*l)
    (hx : Test k X) (hM : mirror ν X (2*k) ≤ D) (hC : prediction X k ≤ C)
    (hh : ∀ L : ℕ, 2*k ≤ L → ∀ F, IsBoundedObservable F → DependsOn F (box k : Set Site) →
      ∀ A : ℝ, 0 ≤ A → (∀ h : ℕ, 2*k ≤ h → h ≤ L → (h:ℝ)^(p:ℝ) * mirror ν F h ≤ A) →
        (L:ℝ)^(p:ℝ) * prediction F L ≤ B * ((k:ℝ)^(p:ℝ) * prediction F k + A)) :
    prediction X l ≤ B * ((2/T)^p * C + D) := by
  have hbox : InBox ν k X := by
    obtain ⟨hm,U,hu⟩ := hx.bounded
    exact ⟨hm,MemLp.of_bound hm.aestronglyMeasurable U
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hu σ)),hx.support⟩
  have hd := (mirror_nonneg ..).trans hM
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh' := hh l ht _ hx.bounded hx.support ((l:ℝ)^p * D) (by positivity)
    (fun h he he' => by
      rw [Real.rpow_natCast]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast he') _)
        ((mirror_antitone hν hbox (by omega) he).trans hM) (mirror_nonneg ..) (by positivity))
  rw [Real.rpow_natCast,Real.rpow_natCast] at hh'
  have hp : (k:ℝ) ≤ (l:ℝ)*(2/T) := by
    rw [← mul_div_assoc,le_div_iff₀ hT,mul_comm (k:ℝ),mul_comm (l:ℝ)]
    exact hr
  refine le_of_mul_le_mul_left (hh'.trans ?_) (pow_pos hl p)
  rw [mul_left_comm ((l:ℝ)^p) B,mul_add ((l:ℝ)^p),← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hp p) hC (prediction_nonneg _ _) (by positivity)) le_rfl) hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
