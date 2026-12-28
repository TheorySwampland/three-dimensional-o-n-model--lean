module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Exterior

/-! A one-arm bound from the exterior pin comparison. Shift the
point of interest across an interior cube before estimating the second
moment in one common larger region. No limiting temperature is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.WallGate (ExteriorPin)
open Ring.Patch (fixed)

variable {β C : ℝ} {r N M : ℕ}

theorem card_left (hr : r ≤ M) : (left r M).card = (box r).card := by
  refine Finset.card_bij (fun i _ => i.val) (fun _ hi => mem_left.mp hi)
    (fun _ _ _ _ he => Subtype.ext he) ?_
  exact fun i hi => ⟨⟨i,Cut.box_subset hr hi⟩,mem_left.mpr hi,rfl⟩

private theorem left_row (hb : β ∈ Set.Ioc 0 betaChi)
    (i : ↥(box M)) (hi : i ∈ left r M) :
    (∑ j ∈ left r M, response (freeGraph hb.1.le (box M)) 1 i j) ≤ X β (2*r) := by
  refine Finset.sum_le_sum_of_injOn (fun j : ↥(box M) => j.val - i.val)
    (fun _ _ _ _ h => Subtype.ext (sub_left_inj.mp h)) ?_
    (fun j _ => Arrival.response_le hb.1.le le_rfl i j) (fun j _ _ => (free_regular hb).nonneg j)
  intro z hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  exact sub_mem_double_box (mem_left.mp hj) (mem_left.mp hi)

theorem inner_square (hp : ExteriorPin C) (hC : 0 ≤ C)
    (hb : β ∈ Set.Ioc 0 betaChi) (hr : 1 ≤ r) (M : ℕ) :
    (∑ i ∈ left r M, fixed (freeGraph hb.1.le (box M)) i (exterior r M))^2 ≤
      C * ((left r M).card * X β (2*r)) := by
  have ha (i : ↥(box M)) (hi : i ∈ left r M) : ‖i.val-0‖ ≤ 2*(r:ℝ) := by
    rw [sub_zero]
    linarith only [mem_box_norm.mp (mem_left.mp hi),Nat.cast_nonneg (α:=ℝ) r]
  have ht (i : ↥(box M)) (hi : i ∈ exterior r M) : (10:ℝ)*r ≤ ‖i.val-0‖ := by
    rw [sub_zero]
    exact mem_exterior.mp hi
  have hd : Disjoint (left r M) (exterior r M) := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    linarith only [ha i hi,ht i hi',show 0 < (r:ℝ) from Nat.cast_pos.mpr hr]
  have h := hp r hr 0 (box M) _ _ ha ht β hb.1.le hb.2 1
  refine (fixed_square (freeGraph hb.1.le (box M)) hd h).trans (mul_le_mul_of_nonneg_left ?_ hC)
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ (left_row hb (M := M) (r := r))

theorem remote_square (hp : ExteriorPin C) (hC : 0 ≤ C)
    (hb : β ∈ Set.Ioc 0 betaChi) (hr : 1 ≤ r)
    (x : ↥(box N)) (S : Finset ↥(box N)) (hS : ∀ i ∈ S, (11:ℝ)*r ≤ ‖i.val-x.val‖) :
    fixed (freeGraph hb.1.le (box N)) x S ^ 2 * (box r).card ≤ C * X β (2*r) := by
  let M := 2*N+r
  have he := card_left (show r ≤ M by unfold M; omega)
  have hc : 0 < ((box r).card : ℝ) := by rw [Pressure.box_card]; positivity
  have hl : (∑ _i ∈ left r M, fixed (freeGraph hb.1.le (box N)) x S) ≤
      ∑ i ∈ left r M, fixed (freeGraph hb.1.le (box M)) i (exterior r M) :=
    Finset.sum_le_sum fun i hi => fixed_translate hb.1.le x S hS le_rfl i (mem_left.mp hi)
  rw [Finset.sum_const,nsmul_eq_mul] at hl
  have hu := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (fixed_nonneg ..)) hl 2).trans
    (inner_square hp hC hb hr M)
  rw [he] at hu
  apply le_of_mul_le_mul_left _ hc
  exact le_trans (le_of_eq (by ring)) (le_trans hu (le_of_eq (by ring)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
