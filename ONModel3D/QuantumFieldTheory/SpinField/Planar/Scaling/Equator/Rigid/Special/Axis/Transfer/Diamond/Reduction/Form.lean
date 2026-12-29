module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Translation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Tip

/-! The finite-diamond angular budget forces zero defect on the exhausted past cone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open MeasureTheory Filter Set
open Critical.Rotation (EnergyPoint)
open Margin (realWindows wedgeCoordinates)
open Projection.Axis (Exhausts baseline defect defect_bound angle_zero)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Real ENNReal

theorem window_defect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {σ : Measure EnergyPoint} {G : Ground E} {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} (hJ : Crossing.InNet G J)
    {x : Lp ℂ 2 σ} {F : ℝ → ℝ → ℝ} {e d c : ℝ}
    (hA : ∀ a b : ℝ, 1 ≤ a → 1 < b → Endpoint (realWindows σ (diamond a b)) x ∧
      form (realWindows σ (diamond a b)) x = baseline e d c a b)
    (hB : ∀ a b : ℝ, 1 ≤ a → 1 < b → Endpoint (physicalDiamond G a b) (J x) ∧
      form (physicalDiamond G a b) (J x) = F a b)
    (hf : ∀ a : ℝ, 1 ≤ a → Smearing (fun u => F a (u-a)) (a+1) e) :
    ∀ᵐ b ∂(volume.restrict (Ioi (1 : ℝ))),
      defect J (realWindows σ (past b)) (Vacuum.network G (wedgeCoordinates '' past b)) x = 0 := by
  let a (n : ℕ) := (n : ℝ)+1
  have ha : Tendsto a atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hm : Monotone a := fun _ _ h => add_le_add_left (Nat.cast_le.mpr h) 1
  have hn (n : ℕ) : 1 ≤ a n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hbound (n : ℕ) (b : ℝ) (hb : 1 < b) :
      baseline e d c (a n) b ≤ F (a n) b ∧
        defect J (realWindows σ (diamond (a n) b)) (physicalDiamond G (a n) b) x ≤
          ENNReal.ofReal (2 * π) * ENNReal.ofReal (F (a n) b - baseline e d c (a n) b) := by
    obtain ⟨hAe,hAval⟩ := hA (a n) b (hn n) hb
    obtain ⟨hBe,hBval⟩ := hB (a n) b (hn n) hb
    have hmap : ∀ z ∈ realWindows σ (diamond (a n) b), J z ∈ physicalDiamond G (a n) b :=
      Angle.maps hJ (diamond_open (a n) b)
    obtain ⟨S,hS⟩ := hAe.standard
    obtain ⟨T,hT⟩ := hBe.standard
    rw [← hS] at hAe hAval hmap ⊢
    rw [← hT] at hBe hBval hmap ⊢
    rw [form_standard] at hAval hBval
    exact defect_bound hmap ((finiteForm_standard S x).mp hAe.finite)
      ((finiteForm_standard T (J x)).mp hBe.finite) hAval hBval.le
  have hz := angle_zero (Y := (1 : ℝ)) (F := fun n => F (a n)) ha
    (fun n => hf (a n) (hn n)) (fun n b hb => (hbound n b hb).1)
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with b hb hb'
  have hK := Angle.exhausts (σ := σ) hm ha b
  have hL : Exhausts (fun n => physicalDiamond G (a n) b)
      (Vacuum.network G (wedgeCoordinates '' past b)) := diamond_exhausts G hm ha b
  apply nonpos_iff_eq_zero.mp
  have hle := (hK.defect_le hL J x).trans
    (liminf_le_liminf (Eventually.of_forall fun n => (hbound n b hb').2))
  rwa [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top, hb, mul_zero] at hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
