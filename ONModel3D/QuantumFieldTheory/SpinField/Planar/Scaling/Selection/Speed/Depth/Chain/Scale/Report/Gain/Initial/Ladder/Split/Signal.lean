module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! In a child tile a row of the parent grid has the same signal
with a precision reduced by the ratio of the box sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split

open MeasureTheory StatisticalMechanics NonGaussian Critical
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Layer.Band.Tree (combine child)
open Recovery.Letter (Window)
open Recovery.Letter.Piece (Index Row Heights Vector cell read continuous_read table coefficient)
open Threshold (boxSum_pos boxSum_mono)
local notation "Ω" => SpinConfiguration 2

variable {q r g n L : ℕ} {c i : Site} {ν : ProbabilityMeasure Ω}

def ratio (ν : ProbabilityMeasure Ω) (g L : ℕ) :=
  boxSum ν (width L) / boxSum ν (width (combine g L))

theorem ratio_mem (hν : IsFreeBoundaryState betaChi ν) (g L : ℕ) :
    ratio ν g L ∈ Set.Ioc (0:ℝ) 1 := by
  refine ⟨div_pos (boxSum_pos hν _) (boxSum_pos hν _),
    (div_le_one (boxSum_pos hν _)).mpr (boxSum_mono hν ?_)⟩
  rw [Recovery.Layer.Band.Tree.width_combine]
  exact Nat.le_mul_of_pos_right _ (Block.width_pos _)

def value (ν : ProbabilityMeasure Ω) (c : Site) (L : ℕ) (hr : r = width g * n) (m : ℝ)
    (w : Site → Heights q) (i : Site) (σ : Ω) : Vector q n := fun k =>
  Real.sqrt (ratio ν g L * (m * (1 + (part hr w i k.1 : ℝ)))) * read ν c L q n i σ k

theorem continuous_value (ν : ProbabilityMeasure Ω) (c : Site) (L : ℕ) (hr : r = width g * n)
    (m : ℝ) (w : Site → Heights q) (i : Site) : Continuous (value ν c L hr m w i) :=
  continuous_pi fun k =>
    continuous_const.mul ((continuous_apply k).comp (continuous_read ν c L q n i))

def window (ν : ProbabilityMeasure Ω) (c : Site) (L : ℕ) (hr : r = width g * n)
    (m : ℝ) (w : Site → Heights q) : Window (Vector q n) c L where
  read := value ν c L hr m w
  measurable i := (continuous_value ν c L hr m w i).measurable
  support i := by
    intro σ τ he
    have h : read ν c L q n i σ = read ν c L q n i τ :=
      (Recovery.Letter.Piece.window ν c L q n).support i he
    funext k
    rw [value,value,h]

private theorem normalize {X Y : ℝ} (hx : 0 < X) (hy : 0 < Y) (t u v : ℝ) :
    Real.sqrt t * (u * (Real.sqrt Y)⁻¹ * v) =
      Real.sqrt (X/Y*t) * (u * (Real.sqrt X)⁻¹ * v) := by
  have h := Real.sqrt_pos.mpr hx
  have h' := Real.sqrt_pos.mpr hy
  rw [Real.sqrt_mul (div_pos hx hy).le,Real.sqrt_div hx.le]
  field_simp

theorem value_child (hν : IsFreeBoundaryState betaChi ν) (c : Site) (L : ℕ)
    (hr : r = width g * n) (m : ℝ) (w : Site → Heights q) (i : Site) (σ : Ω)
    (b : ↥(box g)) (k : Row q n × Fin 2) :
    Draw.projection ν c (combine g L) q r m i σ (w i) (divide q hr (b,k.1),k.2) =
      value ν c L hr m w (child g i b) σ k := by
  simp only [Draw.projection,table,value,Recovery.Letter.Piece.read,part_child,divide_cell,
    Signal.field,Recovery.Letter.Piece.coefficient,
    ← Finset.mul_sum,ratio]
  exact normalize (boxSum_pos hν _) (boxSum_pos hν _) _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split
end
