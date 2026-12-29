module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Critical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the same fine angular grid for both four-hole doubles and the
intermediate periodic rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Pillow

open Filter StatisticalMechanics
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Matrix.Norms.L2Operator

theorem card_total (d a b c : ℕ+) :
    (Fintype.card (Cell (shape (alternate d a) (alternate b c) four)) : ℝ) +
      Fintype.card (Cell (shape (alternate d a) (alternate b c) fourᶜ)) =
      2 * (2*d+2*a : ℕ+).val * (2*b+2*c : ℕ+).val := by
  have h : 8*d.val*b.val ≤ 2*(2*d.val+2*a.val)*(2*b.val+2*c.val) := by
    calc
      _ = 2*(2*d.val)*(2*b.val) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_add_right ..)) (Nat.le_add_right ..)
  have hn :
      Fintype.card (Cell (shape (alternate d a) (alternate b c) four)) +
        Fintype.card (Cell (shape (alternate d a) (alternate b c) fourᶜ)) =
        2 * (2*d+2*a : ℕ+).val * (2*b+2*c : ℕ+).val := by
    rw [card_inside,card_outside]
    exact Nat.add_sub_of_le h
  exact_mod_cast hn

private theorem alternate_bounds {R d a : ℕ+} {C : ℝ}
    (hd : R ≤ d) (hD : d.val ≤ C*R.val) (ha : R ≤ a) (hA : a.val ≤ C*R.val)
    (i : FourIndex) : R ≤ alternate d a i ∧ (alternate d a i).val ≤ C*R.val := by
  unfold alternate
  split
  · exact ⟨hd,hD⟩
  · exact ⟨ha,hA⟩

private theorem shape_bounds (keep : Finset (Tile fourSize)) {R d a b c : ℕ+} {C : ℝ}
    (hd : R ≤ d) (hD : d.val ≤ C*R.val) (ha : R ≤ a) (hA : a.val ≤ C*R.val)
    (hb : R ≤ b) (hB : b.val ≤ C*R.val) (hc : R ≤ c) (hC : c.val ≤ C*R.val) :
    (∀ i j, R ≤ shape (alternate d a) (alternate b c) keep i j) ∧
    (∀ i j, (shape (alternate d a) (alternate b c) keep i j).val ≤ C*R.val) := by
  constructor <;> intro i j <;> fin_cases j
  · exact (alternate_bounds hd hD ha hA i.1.val.1).1
  · exact (alternate_bounds hb hB hc hC i.1.val.2).1
  · exact (alternate_bounds hd hD ha hA i.1.val.1).2
  · exact (alternate_bounds hb hB hc hC i.1.val.2).2

private theorem joined_bounds {R d a : ℕ+} {C : ℝ}
    (hd : R ≤ d) (hD : d.val ≤ C*R.val) (hA : a.val ≤ C*R.val) :
    R ≤ 2*d+2*a ∧ (2*d+2*a : ℕ+).val ≤ (4*C)*R.val := by
  refine ⟨?_,?_⟩
  · change R.val ≤ 2*d.val+2*a.val
    have hn : R.val ≤ d.val := hd
    omega
  · change ((2*d.val+2*a.val : ℕ) : ℝ) ≤ _
    push_cast
    linarith only [hD,hA]

theorem bound :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ d a b c T : ℕ+,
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
        (|Real.log (Matrix.Z n T (i.step 0) (i.step 1)) -
            (Fintype.card (Cell (shape W H four)) : ℝ)*T.val*Flat.pressure| ≤ K*T.val+ε*R.val ∧
          0 ≤ Real.log (Matrix.Z n T (i.step 0) (i.step 1)) -
            T.val * Real.log ‖Matrix.transfer n (i.step 0) (i.step 1)‖ ∧
          Real.log (Matrix.Z n T (i.step 0) (i.step 1)) -
            T.val * Real.log ‖Matrix.transfer n (i.step 0) (i.step 1)‖ ≤ ε*R.val) ∧
        (|Real.log (Matrix.Z n T (o.step 0) (o.step 1)) -
            (Fintype.card (Cell (shape W H fourᶜ)) : ℝ)*T.val*Flat.pressure| ≤ K*T.val+ε*R.val ∧
          0 ≤ Real.log (Matrix.Z n T (o.step 0) (o.step 1)) -
            T.val * Real.log ‖Matrix.transfer n (o.step 0) (o.step 1)‖ ∧
          Real.log (Matrix.Z n T (o.step 0) (o.step 1)) -
            T.val * Real.log ‖Matrix.transfer n (o.step 0) (o.step 1)‖ ≤ ε*R.val) ∧
        (|Real.log (Flat.Z n T B D) - (B.val:ℝ)*D.val*T.val*Flat.pressure| ≤ ε*R.val ∧
          0 ≤ Real.log (Flat.Z n T B D) - T.val * Real.log ‖Flat.layer n B D‖ ∧
          Real.log (Flat.Z n T B D) - T.val * Real.log ‖Flat.layer n B D‖ ≤ ε*R.val) := by
  obtain ⟨K₁,hK₁,hinner⟩ := Thermal.critical (I := ↥four × Bool)
  obtain ⟨K₂,_,houter⟩ := Thermal.critical (I := ↥(fourᶜ) × Bool)
  let K := max K₁ K₂
  refine ⟨K,hK₁.trans (le_max_left _ _),?_⟩
  intro C ε hC hε
  filter_upwards [hinner hC hε,houter hC hε,
    Thermal.periodic (show 0 < 4*C from mul_pos (by norm_num) hC) hε] with
    R hi ho hf d a b c T hd hD ha hA hb hB hc hC' ht hT
  obtain ⟨hsi,hsI⟩ := shape_bounds four hd hD ha hA hb hB hc hC'
  obtain ⟨hso,hsO⟩ := shape_bounds fourᶜ hd hD ha hA hb hB hc hC'
  obtain ⟨hw,hW⟩ := joined_bounds hd hD hA
  obtain ⟨hh,hH⟩ := joined_bounds hb hB hC'
  have hTF : (T.val : ℝ) ≤ (4*C)*R.val :=
    hT.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) (Nat.cast_nonneg R.val))
  filter_upwards [hi _ T (gluing _ _ four) ht hT hsi hsI,
    ho _ T (gluing _ _ fourᶜ) ht hT hso hsO, hf T _ _ ht hw hh hTF hW hH] with n hni hno hnf
  refine ⟨⟨hni.1.trans ?_,hni.2⟩,⟨hno.1.trans ?_,hno.2⟩,hnf⟩
  · exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg T.val)) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg T.val)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Pillow
end
