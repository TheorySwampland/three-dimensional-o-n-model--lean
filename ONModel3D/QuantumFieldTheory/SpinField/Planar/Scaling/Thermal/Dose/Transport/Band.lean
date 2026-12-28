module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Charge

/-! A common enclosing wall at a controlled multiple of the diameter.
It contains every shifted fourfold cube, and its half-radius interior
contains all labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Forest Cumulant Prediction Finset
open Induction (Diameter)
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] {x : I → LatticeBond}
  {D B η : ℝ} {k m l n : ℕ} {r : I → ℝ} {g : I → I} {s : Finset I}

structure Band (k : ℕ) (B η D : ℝ) (n : ℕ) : Prop where
  step : 0 < k
  far : 64 * (k:ℝ) ≤ B
  pos : 0 < η
  small : η ≤ 1
  unit : 1 ≤ D
  lower : B * D ≤ n
  upper : (n : ℝ) ≤ (B+1)*D

theorem Band.big (h : Band k B η D n) : 64 ≤ B := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from h.step)
  linarith only [hk,h.far]

theorem Band.one (h : Band k B η D n) : 1 ≤ B := by linarith only [h.big]

theorem Band.long (h : Band k B η D n) : k ≤ n := by
  have hl := le_mul_of_one_le_right (zero_le_one.trans h.one) h.unit
  exact Nat.cast_le.mp (by linarith only [h.far,h.lower,hl,Nat.cast_nonneg (α := ℝ) k] :
    (k : ℝ) ≤ n)

theorem Band.half (h : Band k B η D n) : D ≤ ↑(n/2 : ℕ) := by
  have he : (n:ℝ) ≤ 2 * ((n/2 : ℕ):ℝ) + 1 :=
    by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have h₁ := mul_le_mul_of_nonneg_right h.big (zero_le_one.trans h.unit)
  linarith only [h₁,h.lower,h.unit,he]

theorem Band.radius (h : Band k B η D n) (hd : Diameter x D) (hr : Near D m x r)
    (A : Finset I) : 32 * (Prediction.radius B η x r A : ℝ) ≤ B * D := by
  have hb := zero_le_one.trans h.one
  have hd' := zero_le_one.trans h.unit
  refine (radius_le ..).trans (max'_le (scales B η x r A) _ _ fun y hy => ?_)
  rcases mem_insert.mp hy with rfl | hy
  · exact mul_nonneg hb hd'
  rcases mem_union.mp hy with hy | hy
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mul_le_mul (h.small.trans h.one) (hr.2 i).1 (hr.1 i).1.le hb
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hy
    refine mul_le_mul_of_nonneg_left ?_ hb
    unfold distance
    split_ifs
    · exact hd'
    · exact hd.1 i j

def center (x : I → LatticeBond) (z : I) (A : Cell g s) : Site :=
  -(x z).1 + (x (pivot A)).1

theorem Band.inside (h : Band k B η D n) (hd : Diameter x D) (hr : Near D m x r)
    (z : I) (g : I → I) (s : Finset I) :
    Inside n (fun A : Cell g s => center x z A)
      (fun A => Prediction.radius B η x r A.val) := by
  intro A
  have hi := hd.1 (pivot A) z
  unfold gap at hi
  dsimp only [center]
  rw [← sub_eq_neg_add]
  have hm := mul_le_mul_of_nonneg_right h.big (zero_le_one.trans h.unit)
  linarith only [hi,hm,h.lower,h.unit,h.radius hd hr A.val]

theorem Band.clear (h : Band k B η D n) (hs : Separated m B η x r g)
    (z : I) (s : Finset I) :
    Clear (fun A : Cell g s => center x z A) (fun A => Prediction.radius B η x r A.val)
      (activeSet k B η x r g s) := by
  intro A hA
  obtain ⟨hr,ha⟩ := Prediction.clear s h.step h.one hs A hA
  refine ⟨hr,fun A' hne => ?_⟩
  unfold center
  rw [dist_add_left]
  exact ha _ hne

def margin (k : ℕ) (B η : ℝ) : ℝ := scale k η / (2*(B+1))

theorem Band.margin_pos (h : Band k B η D n) : 0 < margin k B η :=
  div_pos (scale_pos h.step h.pos) (by have := h.one; positivity)

theorem Band.fraction (h : Band k B η D n) {w : ℝ} (hw : D ≤ 2*w) :
    margin k B η * n ≤ scale k η * w := by
  have hm : (n:ℝ) ≤ w * (2*(B+1)) := h.upper.trans (by
    have := mul_le_mul_of_nonneg_left hw (by have := h.one; positivity : 0 ≤ B+1)
    linarith only [this])
  rw [margin,div_mul_eq_mul_div,div_le_iff₀ (by have := h.one; positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (scale_pos h.step h.pos).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
