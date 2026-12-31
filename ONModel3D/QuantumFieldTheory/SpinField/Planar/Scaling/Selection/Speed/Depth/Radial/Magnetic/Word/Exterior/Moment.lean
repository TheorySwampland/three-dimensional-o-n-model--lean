module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Interpolation

/-! All finite windows of a fixed residual functional have
polynomial moments. The support radius controls the constants even
when the number of letters in the window is large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (e : Estimates hk) (L : Module.Dual ℝ (regular hk)) (S : Finset Site)

open Magnetic.Word.Density (probe Estimate cost series order all_moments weight_nonneg)

theorem table_moment {p : ℕ} (hp : 0 < p) : moment p (table e L S)^p =
    ∑ x, entries q S x * |ratio e L S x|^p := by
  rw [Insertion.moment_integral _ hp]
  have he := Meet.Erase.expand_law hk S (fun x => |ratio e L S x|^p)
  rw [Meet.Restart.Layer.law_integral] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [Meet.Terminal.evaluate_word q S (ratio e L S),
    Meet.Terminal.evaluate_word q S (fun x => |ratio e L S x|^p)] with x hx hy
  change ‖((Hilbert.tests q).expand S (ratio e L S)) x‖^p = _
  rw [hx,Real.norm_eq_abs,hy]
  rfl

variable {L}

theorem growth (hL : L ∈ space hk) (p : ℕ) (hp : 2 ≤ p) :
    ∃ E ≥ (0:ℝ), ∃ D : ℕ, ∀ n, ∀ S ⊆ box n,
      moment p (table e L S) ≤ E * stageWeight D n := by
  obtain ⟨d,hd⟩ := probe hL
  obtain ⟨C,hC,B,hB,D,h⟩ := hd (order d p)
  have hs : 0 ≤ series := tsum_nonneg fun _ => by positivity
  have h₀ : 0 ≤ Magnetic.Word.Density.cost C d p := by unfold Magnetic.Word.Density.cost; positivity
  refine ⟨1+((C+1)^p + Magnetic.Word.Density.cost C d p * B * series),by positivity,D,fun n S hS => ?_⟩
  by_cases ht : 1 ≤ moment p (table e L S)
  · have he : Estimate (entries q S) (ratio e L S) (order d p) d C (B * stageWeight D n) :=
      fun t f hf => by rw [← charge e L S]; exact h n S hS t f hf
    refine le_trans (le_self_pow₀ ht (by omega : p ≠ 0)) ?_
    rw [table_moment e L S (by omega : 0 < p)]
    refine le_trans (all_moments he (fun x => ((source hk).positive S x).le)
      (Meet.Reading.total q S) hC (mul_nonneg hB (weight_nonneg ..))) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (weight_nonneg ..))
    rw [add_mul]
    refine add_le_add (le_mul_of_one_le_right (by positivity) (weight_one ..)) ?_
    exact le_of_eq (by ac_rfl)
  exact (le_of_not_ge ht).trans (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (weight_one ..))

theorem moderate_table (hL : L ∈ space hk) : Moderate (fun n => table e L (box n)) := by
  intro p hp
  obtain ⟨E,hE,D,h⟩ := growth e hL p hp
  exact ⟨D,E,hE,.of_forall fun n => h n _ le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
