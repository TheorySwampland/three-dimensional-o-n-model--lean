module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Green
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Physical

/-! A normalized dual frame is obtained from the same Hilbert-space
splitting as the columns. At cutoff three it also reads the original
formal observables without changing any coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Mark.Shift (lift_level)
open Letter.Center (reading)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "I" => EnergyIndex v T d

theorem Frame.rows (z : Frame s T d) (hT : 3 ≤ T) (hd : d ≤ T)
    (ho : Outer v T) (hi : Inner v T) : Nonempty (Rows z) := by
  obtain ⟨U,G,h⟩ := energy_split v hT hd ho hi (absolute v hT)
  obtain ⟨D,L,hD,_,_,hm⟩ := lift_level (dual_split v hT hd ho h) (adjoint_start s d)
  let F := fun i => reading (D i)
  have hF (i : I) (x : Test) :
      F i (rescale s d x) = F i x + ∑ k, L k i * F k x := by
    unfold F
    rw [← read_adjoint,hm]
    have hread :
        reading (D i + ∑ k, L k i • D k) = reading (D i) + ∑ k, L k i • reading (D k) := by
      apply scalar_ext
      intro y
      simp only [Letter.Center.reading_embed,LinearMap.add_apply,LinearMap.sum_apply,
        LinearMap.smul_apply,map_add,map_sum,evaluate_smul,smul_eq_mul]
    rw [hread]
    simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have hv : constantCoeff.mapMatrix (overlap F z.column) = 1 := by
    ext i j
    change constantCoeff (reading (D i) (z.column j)) = (1 : Matrix I I ℝ) i j
    rw [reading_origin,hD,Matrix.one_apply]
    have hn := congrArg constantCoeff (z.normal i j)
    rw [← coeff_zero_eq_constantCoeff_apply,evaluate_coeff] at hn
    simpa only [apply_ite constantCoeff,map_one,map_zero] using hn
  obtain ⟨B,hB,hB',hb⟩ := inverse_of_constant hv
  obtain ⟨hcol,hmove⟩ := align (D := F) (V := z.column) (L := z.increment) (H := Lᵀ)
    (T := rescale s d) hB hB' z.motion hF
  refine ⟨⟨fun i => ∑ k, B i k • F k,?_,hcol,hmove⟩⟩
  intro i x
  exact (leading_row D hb i x).trans (congrArg (fun g : Dual ℝ (regular v.fixed) =>
    g (term 0 x)) (hD i))

theorem projections (s : Setup v r) (hT : 3 ≤ T) (ho : Outer v T) (hi : Inner v T) :
    ∀ d ≤ T, ∃ z : Frame s T d, Nonempty (Rows z) := by
  intro d hd
  obtain ⟨z⟩ := frame s hT hd ho hi
  exact ⟨z,z.rows hT hd ho hi⟩

variable {he : Low.Outer v}

def ofLow (z : Local.Level s he d) : Frame s 3 d where
  column := z.column
  increment := z.increment
  base := z.base
  normal i j := by rw [energy_readings_three he]; exact z.normal i j
  zero := z.zero
  motion := z.motion

def lowRows {z : Local.Level s he d} (p : Local.Projection z) : Rows (ofLow z) where
  row := p.row
  base i x := by rw [energy_readings_three he]; exact p.base i x
  exact_column := p.exact_column
  motion := p.motion

theorem lowRows_operator {z : Local.Level s he d} (p : Local.Projection z) :
    (lowRows p).operator = p.operator := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
