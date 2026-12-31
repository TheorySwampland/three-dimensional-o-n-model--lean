module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher.Mark

/-! Return to the unnormalized outer reading on a fixed cube. Its price
and that of the ordinary expectation differ only by the peak normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical Stress Filter MeasureTheory
open Stress.Fixed (Observable)
open Detect (Row)
open Truncate (Strong)
open Truncate.IR (response)
open NonGaussian.Bridge.Arm (readCharge)

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

structure Data (β : ℝ) (μ : Collision.State) (q : Charge Site) (R : ℕ) (M N : ℝ) : Prop where
  row : Row β μ
  large : 0 < R
  positive : 0 < N
  charge : 0 < readCharge μ q
  reader : Reader β R (outer μ q)
  plain : Strong β 128 (fun X => ∫ σ, X σ ∂μ.toMeasure) R M
  marked : Strong β 128 (outer μ q) R (M*N)

theorem row_data (b : Insertion.Base ν S hS p) (s : Sequence ν) (hs : s.Bounds) (K : ℕ) :
    ∃ M > (0:ℝ), ∀ᶠ i in atTop, Data (s.β i) (s.law i) (dipole (s.a i) (s.b i))
      ((K+1)*s.n i) M (s.N i) := by
  obtain ⟨C,hC,hc⟩ := expect_bound
  obtain ⟨D,hD,hd⟩ := hs.bound (K+1) (by omega)
  have hc' := zero_le_one.trans hC
  refine ⟨max C D,lt_max_of_lt_right hD,?_⟩
  filter_upwards [s.rows b,hs.reader (K+1) (by omega),hd] with i hi hl h
  have hr := Nat.mul_pos (Nat.succ_pos K) (s.pos i)
  have hn := s.norm i
  refine ⟨hi,hr,hn,hs.positive i,?_,?_,?_⟩
  · have he : s.N i • s.l i = outer (s.law i) (dipole (s.a i) (s.b i)) := by
      funext X
      rw [Pi.smul_apply,smul_eq_mul,Sequence.l,response,mul_div_cancel₀ _ hn.ne']
    rw [← he]
    exact hl.scale _
  · exact (Truncate.strong_of_bounded (hc _ _ hi _ hr) (by decide) hc').weaken (le_max_left ..)
  intro X hX hx
  have hu := (h.weaken (le_max_right C D)) X hX hx
  rw [Sequence.l,response,abs_div,abs_of_pos hn,div_le_iff₀ hn,mul_right_comm] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement
end
