module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Finite

/-! The density-normalized one-root cost in a finite free box.
Changing back to axial normalization costs a fixed factor, including
outside the mass window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing

open Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (boxDensity)

variable {β A B : ℝ} {N L i j : ℕ}

abbrev density (β : ℝ) (i : ℕ) := boxDensity (XY.freeState β) (2^i)

/-- Equivalently the ordinary visit times the box density is bounded
by A times the first row average and any bound for the other row. -/
def Cost (hb : β ∈ Set.Ioc 0 betaChi) (A : ℝ) (N L i : ℕ) : Prop :=
  Linear.Root hb.1.le (A * g β i / density β i) N L i

theorem density_pos (hb : β ∈ Set.Ioc 0 betaChi) (i : ℕ) : 0 < density β i :=
  div_pos (positive hb _) (by positivity)

variable {hb : β ∈ Set.Ioc 0 betaChi}

theorem Cost.mono (h : Cost hb A N L i) (hA : A ≤ B) : Cost hb B N L i :=
  Linear.Root.mono h (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hA (free_axial_pos hb.1 _).le) (density_pos hb _).le)

theorem Cost.root (h : Cost hb A N L i) (hA : 0 ≤ A) :
    Linear.Root hb.1.le (pointDecayConstant * A) N L i := by
  refine Linear.Root.mono h ((div_le_iff₀ (density_pos hb _)).mpr ?_)
  have hu : g β i ≤ pointDecayConstant * density β i :=
    Record.Axis.regular_upper (free_regular hb) (one_le_pow₀ one_le_two)
  exact (mul_le_mul_of_nonneg_left hu hA).trans_eq (by ring)

theorem of_field (hb : β ∈ Set.Ioc 0 betaChi) (h : Source.Single hb.1.le A N L i) :
    Cost hb A N L i := by
  intro q z hq a b ha hb' V hV hv
  have hg : 0 < g β i := free_axial_pos hb.1 _
  have hd := density_pos hb i
  have he := (h q z hq a b ha hb').remove hq.nonneg hd.le hV hv
  apply le_of_mul_le_mul_right _ hd
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right he hg.le).trans_eq ?_)
  · apply le_of_eq
    unfold density
    ring
  · field_simp

theorem fixed (i : ℕ) :
    ∃ A > (0:ℝ), ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi, ∀ N L : ℕ,
      1 ≤ L → Cost (in_band hb) A N L i := by
  have hc := NonGaussian.Threshold.betaChi_pos
  have hd := density_pos (show betaChi ∈ Set.Ioc 0 betaChi from ⟨hc,le_rfl⟩) i
  have hg : 0 < g (betaChi/2) i := free_axial_pos (half_pos hc) _
  have hcard : 0 < ((box (3*2^i)).card : ℝ) := by rw [Pressure.box_card]; positivity
  refine ⟨((box (3*2^i)).card:ℝ) * density betaChi i / g (betaChi/2) i,by positivity,
    fun β hb N L hL => ?_⟩
  have hv : g (betaChi/2) i ≤ g β i := Threshold.free_twoPoint_mono (half_pos hc).le hb.1 _
  have hu : density β i ≤ density betaChi i :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
      Threshold.free_twoPoint_mono (in_band hb).1.le hb.2 x) (by positivity)
  refine (Linear.root_finite (in_band hb).1.le hL N i).mono
    ((le_div_iff₀ (density_pos (in_band hb) _)).mpr ?_)
  refine (mul_le_mul_of_nonneg_left hu hcard.le).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hg]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing
