module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow.Bound

/-! One angular resolution suffices for the two doubled domains and the flat section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pillow

open Filter StatisticalMechanics
open Planar.Recovery.Plane.Pressure.Thermal (Cell)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow
open scoped Matrix.Norms.L2Operator

theorem bound :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b c T : ℕ+),
        R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
        R ≤ T → T.val ≤ C*R.val →
      ∀ᶠ n in atTop,
        let W := alternate d a
        let H := alternate b c
        let i := gluing W H four
        let o := gluing W H fourᶜ
        let B : ℕ+ := 2*d+2*a
        let D : ℕ+ := 2*b+2*c
        (|Real.log (Periodic.Z β n T (i.step 0) (i.step 1)) -
            (Fintype.card (Cell (shape W H four)) : ℝ)*T.val*Strip.Flat.pressure β| ≤ K*T.val+ε*R.val ∧
          0 ≤ Real.log (Periodic.Z β n T (i.step 0) (i.step 1)) -
            T.val * Real.log ‖Periodic.transfer β n (i.step 0) (i.step 1)‖ ∧
          Real.log (Periodic.Z β n T (i.step 0) (i.step 1)) -
            T.val * Real.log ‖Periodic.transfer β n (i.step 0) (i.step 1)‖ ≤ ε*R.val) ∧
        (|Real.log (Periodic.Z β n T (o.step 0) (o.step 1)) -
            (Fintype.card (Cell (shape W H fourᶜ)) : ℝ)*T.val*Strip.Flat.pressure β| ≤ K*T.val+ε*R.val ∧
          0 ≤ Real.log (Periodic.Z β n T (o.step 0) (o.step 1)) -
            T.val * Real.log ‖Periodic.transfer β n (o.step 0) (o.step 1)‖ ∧
          Real.log (Periodic.Z β n T (o.step 0) (o.step 1)) -
            T.val * Real.log ‖Periodic.transfer β n (o.step 0) (o.step 1)‖ ≤ ε*R.val) ∧
        (|Real.log (Strip.Flat.Z β n T B D) - (B.val:ℝ)*D.val*T.val*Strip.Flat.pressure β| ≤ ε*R.val ∧
          0 ≤ Real.log (Strip.Flat.Z β n T B D) - T.val * Real.log ‖Strip.Flat.layer β n B D‖ ∧
          Real.log (Strip.Flat.Z β n T B D) - T.val * Real.log ‖Strip.Flat.layer β n B D‖ ≤ ε*R.val) := by
  obtain ⟨K₁,hK₁,hinner⟩ := Periodic.glued (I := ↥four × Bool)
  obtain ⟨K₂,_,houter⟩ := Periodic.glued (I := ↥(fourᶜ) × Bool)
  let K := max K₁ K₂
  refine ⟨K,hK₁.trans (le_max_left _ _),?_⟩
  intro C ε hC hε
  filter_upwards [hinner hC hε,houter hC hε,
    Periodic.periodic (show 0 < 4*C from mul_pos (by norm_num) hC) hε] with
    R hi ho hf β d a b c T hd hD ha hA hb hB hc hC' ht hT
  obtain ⟨hsi,hsI⟩ := shape_bounds four hd hD ha hA hb hB hc hC'
  obtain ⟨hso,hsO⟩ := shape_bounds fourᶜ hd hD ha hA hb hB hc hC'
  obtain ⟨hw,hW⟩ := joined_bounds hd hD hA
  obtain ⟨hh,hH⟩ := joined_bounds hb hB hC'
  have hTF : (T.val : ℝ) ≤ (4*C)*R.val :=
    hT.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) (Nat.cast_nonneg R.val))
  filter_upwards [hi β _ T (gluing _ _ four) ht hT hsi hsI,
    ho β _ T (gluing _ _ fourᶜ) ht hT hso hsO, hf β T _ _ ht hw hh hTF hW hH] with n hni hno hnf
  refine ⟨⟨hni.1.trans ?_,hni.2⟩,⟨hno.1.trans ?_,hno.2⟩,hnf⟩
  · exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg T.val)) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg T.val)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pillow
end
