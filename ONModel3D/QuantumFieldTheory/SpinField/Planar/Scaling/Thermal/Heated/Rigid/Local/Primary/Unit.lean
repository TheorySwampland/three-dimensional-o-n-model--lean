module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Power

/-! The magnetic unit absorbs the level at the chosen record radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory
open Horizon (Scale)
open Length.Weak (level)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ : ℝ} {m : Scale ν S hS p Q}
    {a : ℕ → ℕ}

theorem unit_level (r : Bond.Radial Q Δ μ) (hu : ∀ i, m.u i = 64*a i)
    (hm : Tendsto (fun n => (a n:ℝ) * Thermal.m (m.β n)) atTop (𝓝 0)) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, m.unit r i * level (m.β i) (a i) ≤ C := by
  have hm' : Tendsto (fun n => (m.u n:ℝ)*Thermal.m (m.β n)) atTop (𝓝 0) := by
    have hh := hm.const_mul 64
    rw [mul_zero] at hh
    refine hh.congr fun n => ?_
    rw [hu,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  obtain ⟨B,hB,hb⟩ := level_upper m r hm'
  have h := hb (by norm_num) (fraction hu 1)
  have hp : 0 < (1/64:ℝ)^Δ := by positivity
  refine ⟨B/((1/64:ℝ)^Δ),by positivity,?_⟩
  filter_upwards [h] with i hi
  rw [le_div_iff₀' hp,← mul_assoc]
  simpa only [Nat.cast_one,one_mul] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
