module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Partition.Rate

/-! Saturate the first colour up to the radial bound at both ends.
In the second colour the same interior coupling remains available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Pair

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm.Band
open Path Sign.Partition
open XY.Current (internalBonds)

variable {Ω S T : Finset Site} {d : ℝ} {p : Node Ω → ℝ}

def height (d : ℝ) (S T : Finset Site) (p : Node Ω → ℝ) (x : ↥Ω) : ℝ :=
  if x.val ∈ S ∪ T then d else p (0, x)

def full (d : ℝ) (S T : Finset Site) (p : Node Ω → ℝ) (e : ↥(internalBonds Ω)) :=
  betaChi * height d S T p (Angle.start Ω e) * height d S T p (Angle.stop Ω e)

theorem height_bound (hd : 0 ≤ d) (hp : Capped d S T p) (x : ↥Ω) :
    height d S T p x ∈ Set.Icc (0 : ℝ) d := by
  unfold height
  split
  · exact ⟨hd, le_rfl⟩
  · exact ⟨(hp.legal.bound _).1, hp.cap _⟩

theorem full_nonneg (hd : 0 ≤ d) (hp : Capped d S T p) :
    0 ≤ full d S T p := fun _ =>
  mul_nonneg (mul_nonneg betaChi_pos.le (height_bound hd hp _).1) (height_bound hd hp _).1

theorem full_le (hd : 0 ≤ d) (hp : Capped d S T p) :
    full d S T p ≤ fun _ => betaChi * d * d := fun _ =>
  mul_le_mul (mul_le_mul_of_nonneg_left (height_bound hd hp _).2 betaChi_pos.le)
    (height_bound hd hp _).2 (height_bound hd hp _).1 (mul_nonneg betaChi_pos.le hd)

variable (M : Model Ω S T)

theorem endpoint_le (hp : Capped d S T p) (i : Fin 2) (x : ↥Ω) :
    M.coeff i x * p (i, M.owner i x) ≤ height d S T p x := by
  by_cases hx : x.val ∈ S ∪ T
  · rw [height, ite_eq_left hx]
    exact (mul_le_of_le_one_left (hp.legal.bound _).1 (M.bound _ _).2).trans (hp.cap _)
  rw [height, ite_eq_right hx, M.unit i _ hx, M.inside i _ hx, one_mul, hp.legal.same x hx i 0]

theorem coupling_le (hd : 0 ≤ d) (hp : Capped d S T p) (i : Fin 2) :
    (reduced M hp.legal).coupling (common S T p) i ≤ full d S T p := by
  intro e
  rw [coupling_eq]
  let x := Angle.start Ω e
  let y := Angle.stop Ω e
  by_cases h : x.val ∈ S ∪ T ∧ y.val ∈ S ∪ T
  · rw [show M.base i e = 0 from ite_eq_left h, zero_mul, zero_mul]
    exact full_nonneg hd hp e
  rw [show M.base i e = betaChi * M.coeff i x * M.coeff i y from ite_eq_right h]
  change _ * p (i, M.owner i x) * p (i, M.owner i y) ≤ _
  calc
    _ = betaChi * (M.coeff i x * p (i, M.owner i x)) *
        (M.coeff i y * p (i, M.owner i y)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (endpoint_le M hp i x) betaChi_pos.le)
      (endpoint_le M hp i y) (mul_nonneg (M.bound _ _).1 (hp.legal.bound _).1)
      (mul_nonneg betaChi_pos.le (height_bound hd hp _).1)

theorem erased_le (hp : Capped d S T p) (i : Fin 2) :
    Sign.eraseEnds (region Ω S ∪ region Ω T) (Angle.start Ω) (Angle.stop Ω)
      (full d S T p) ≤ (reduced M hp.legal).coupling (common S T p) i := by
  intro e
  unfold Sign.eraseEnds
  split
  · exact Sign.coupling_nonneg _ (common_bound hp.legal) i e
  rename_i h
  have hx := Sign.noend (not_or.mp h).1
  have hy := Sign.noend (not_or.mp h).2
  have hn : ¬ ((Angle.start Ω e).val ∈ S ∪ T ∧ (Angle.stop Ω e).val ∈ S ∪ T) :=
    fun he => hx he.1
  rw [coupling_eq]
  simp only [Model.base, ite_eq_right hn, Model.start, Model.stop, M.unit i _ hx, M.unit i _ hy,
    M.inside i _ hx, M.inside i _ hy, full, height, ite_eq_right hx, ite_eq_right hy,
    hp.legal.same _ hx i 0, hp.legal.same _ hy i 0, mul_one, le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Pair
end
