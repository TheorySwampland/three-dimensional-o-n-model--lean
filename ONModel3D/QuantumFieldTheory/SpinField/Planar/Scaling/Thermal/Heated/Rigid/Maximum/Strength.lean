module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Definition

/-! The smallest nonnegative bound in the prediction norm is attained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

def strength (β : ℝ) (l : Observable → ℝ) (R : ℕ) : ℝ :=
  sInf {B : ℝ | 0 ≤ B ∧ Strong β 128 l R B}

theorem strength_le (hC : 0 ≤ C) (hl : Strong β 128 l R C) : strength β l R ≤ C :=
  csInf_le ⟨0,fun _ h => h.1⟩ ⟨hC,hl⟩

theorem strength_attained (hC : 0 ≤ C) (hl : Strong β 128 l R C) :
    0 ≤ strength β l R ∧ Strong β 128 l R (strength β l R) := by
  have hs : {B : ℝ | 0 ≤ B ∧ Strong β 128 l R B}.Nonempty := ⟨C,hC,hl⟩
  refine ⟨le_csInf hs fun _ h => h.1,fun X hX hd => ?_⟩
  rcases (high_nonneg β 128 X R).eq_or_lt with he|hp
  · exact (hl X hX hd).trans_eq (by rw [← he,mul_zero,mul_zero])
  exact (div_le_iff₀ hp).mp (le_csInf hs fun _ h =>
    (div_le_iff₀ hp).mpr (h.2 X hX hd))

theorem strength_sharp (h : 0 < strength β l R) :
    ¬ Strong β 128 l R (strength β l R / 2) :=
  fun hl => (half_lt_self h).not_ge (strength_le (half_pos h).le hl)

theorem scale_reader (h : Reader β R (outer μ (dipole a b))) (N : ℝ) :
    Reader β R (response μ a b N) := by
  have he : response μ a b N = N⁻¹ • outer μ (dipole a b) := by
    funext X
    rw [response,div_eq_inv_mul]
    rfl
  rw [he]
  exact h.scale _

theorem scaled (hN : 0 < N) (h : Strong β 128 (outer μ (dipole a b)) R (N*C)) :
    Strong β 128 (response μ a b N) R C := by
  intro X hX hX'
  rw [response,abs_div,abs_of_pos hN,div_le_iff₀' hN,← mul_assoc]
  exact h _ hX hX'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
