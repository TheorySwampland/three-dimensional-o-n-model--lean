module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Protection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross

/-! Pair two local functions on an arbitrary common observation
table. Conditioning a bounded function on a subset preserves the
same pointwise bound because every report has positive mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit (source)
open Meet.Reading.Orbit.Insertion (moment Supported)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {q : Letters A} {K : Channel (width m) A} (hk : K.push q = q)
    {S T U J : Finset Site} {B : ℝ}
local notation "Y" => Hilbert.tests q

include hk

theorem read_product (hs : S ⊆ J) (ht : T ⊆ J)
    (f : (↥S → A) → ℝ) (g : (↥T → A) → ℝ) :
    ∑ x, entries q J x * (f (project hs x) * g (project ht x)) =
      ⟪(Y).expand S f,(Y).expand T g⟫ := by
  rw [Tests.expand_refine _ hs,Tests.expand_refine _ ht]
  exact Meet.Fisher.expand_pair (source hk).positive (f ∘ project hs) (g ∘ project ht)

theorem bounded_average (hs : S ⊆ J) (ht : T ⊆ J)
    (f : (↥S → A) → ℝ) (hf : ∀ x, |f x| ≤ B) (y : ↥T → A) :
    |(source hk).average T y ((Y).expand S f)| ≤ B := by
  have h₀ := (source hk).positive T y
  apply le_of_mul_le_mul_left _ h₀
  rw [← abs_of_pos h₀,← abs_mul,← inner_average hk,abs_of_pos h₀,
    Tests.expand_refine _ hs,Tests.expand,inner_sum]
  have he (x : ↥J → A) : ⟪(Y).word T y,(Y).word J x⟫ =
      entries q J x * (if project ht x = y then 1 else 0) := by
    rw [real_inner_comm,inner_average hk,(source hk).known ht]
  simp only [real_inner_smul_right,he]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hq : entries q T y = ∑ x : ↥J → A with project ht x = y, entries q J x :=
    (fiber q.toMeasure ht y).symm
  rw [hq,sum_mul,sum_filter]
  refine sum_le_sum fun x _ => ?_
  split
  · rw [mul_one,abs_mul,abs_of_pos ((source hk).positive ..),mul_comm]
    exact mul_le_mul_of_nonneg_left (hf _) ((source hk).positive ..).le
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
