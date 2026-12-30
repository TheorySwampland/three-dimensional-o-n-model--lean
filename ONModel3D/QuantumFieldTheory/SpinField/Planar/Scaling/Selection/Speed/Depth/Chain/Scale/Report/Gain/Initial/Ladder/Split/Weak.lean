module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! When a fixed number of rows is kept in each child the
parent signal on that child tends to zero. Neither the public label
nor the mesh of the Gaussian grid enters the threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split

open MeasureTheory StatisticalMechanics Critical NonGaussian Filter
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band.Tree (combine width_combine)
open Recovery.Layer.Match.Stair (Region)
open Recovery.Letter (Sensor)
open Recovery.Letter.Piece (Row Heights Vector)
open Recovery.Letter.Quantize (Plan)
open Recovery.Letter.Quantize.Shift (constant constant_pos)
open Recovery.Letter.Sensor (noise)
open Block (width)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {q n r g L : ℕ} {m η B δ : ℝ} {ν μ : ProbabilityMeasure Ω} {c i : Site}

theorem ratio_scale (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hB : 0 < B)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) B r) (g L : ℕ) :
    ratio ν g L ≤ B * (width g:ℝ)⁻¹ := by
  have hw : width L ≤ width (combine g L) := by exact_mod_cast Sheet.child_width g L
  have hl : 0 < (width L:ℝ) := Nat.cast_pos.mpr (Block.width_pos L)
  have hk : (width L:ℝ) / width (combine g L) = (width g:ℝ)⁻¹ := by
    rw [width_combine,Nat.cast_mul]
    field_simp
  have ht := hg _ _ (Block.width_pos L) hw
  rw [hk] at ht
  refine ((div_le_iff₀ (Threshold.boxSum_pos hν _)).mpr ht).trans
    (mul_le_mul_of_nonneg_left ?_ hB.le)
  have hw' : 1 ≤ (width g:ℝ) := by exact_mod_cast Block.width_pos g
  have hp : 0 < (width g:ℝ) := zero_lt_one.trans_le hw'
  exact (Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hw')
    (show (1:ℝ) ≤ 3/2 + η by linarith)).trans_eq (Real.rpow_one _)

private theorem small (q n : ℕ) (m B : ℝ) (hδ : 0 < δ) :
    ∀ᶠ g : ℕ in atTop, constant (Row q n) * envelope q n m (B * (width g:ℝ)⁻¹) ≤ δ := by
  have hw : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun g => show g ≤ width g by unfold width; omega) tendsto_id
  have hi := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hw).inv_tendsto_atTop
  have hs := ((((hi.const_mul B).mul_const (m*2)).sqrt.mul_const
    (Fintype.card (Row q n × Fin 2) : ℝ)).const_mul (constant (Row q n)))
  simp only [mul_zero,zero_mul,Real.sqrt_zero] at hs
  exact hs.eventually_le_const hδ

theorem weak (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hB : 0 < B)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) B r)
    (q n : ℕ) (hm : 0 < m) (hδ : 0 < δ) :
    ∀ᶠ g : ℕ in atTop, ∀ {r : ℕ} (hr : r = width g * n)
      {H : Type} [MeasurableSpace H] (P : Plan H (volume : Measure (Heights q)))
      (w : Site → H) (c : Site) (L : ℕ) (V : Finset Site),
      (chunk P ν c L hr m w).Close (noise (symbol P.size 0) c L) V δ := by
  filter_upwards [small q n m B hδ] with g hs
  intro r hr H _ P w c L V v _ i hi
  let X := value ν c L hr m (level P ∘ w) i
  let Y := chunk P ν c L hr m w
  let Z := noise (symbol P.size (0 : Vector q n)) c L
  have hμ : Region (Recovery.Letter.Change.free c L v) c L i :=
    Recovery.Layer.Match.Draw.reference c L hi
  obtain ⟨hint,hx⟩ := value_bound hν hr hm (level P ∘ w) hμ (ratio_scale hν hη hB hg g L)
  refine (integral_mono ((Y.distance_test Z i).integrable _)
    (hint.const_mul (constant (Row q n))) fun σ => ?_).trans ?_
  · exact ((plain P.size).partition _).variation (F := fun _ => X σ) (G := fun _ => 0)
      (d := ‖X σ‖) measurable_const measurable_const (fun _ => by simp)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hx (constant_pos _).le).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Split
end
