module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Item
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity

/-! The cost of requiring separation from a finite list of extra centers is controlled by the number of labels. The centers may coincide or move with the measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region

open Filter MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point radius)
open scoped Classical Topology

open Set
open Volume (center unitVolume unitVolume_pos)
variable {a : ℝ}

def ball (z : Point 2) (a : ℝ) := {x | radius (x-z) < a}

theorem measurable_ball (z : Point 2) (a : ℝ) : MeasurableSet (ball z a) :=
  measurableSet_lt (measurable_radius.comp (measurable_id'.sub measurable_const)) measurable_const

theorem measure_ball (z : Point 2) (a : ℝ) :
    volume (ball z a) = volume (Metric.ball (center z) a) := by
  have he : ball z a = center ⁻¹' Metric.ball (center z) a := by
    ext x
    rw [mem_preimage,Metric.mem_ball,Volume.dist_center]
    rfl
  rw [he]
  exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage measurableSet_ball.nullMeasurableSet

theorem volume_ball (z : Point 2) (ha : 0 ≤ a) :
    volume.real (ball z a) = a^3*unitVolume := by
  rw [measureReal_def,measure_ball,← measureReal_def]
  rcases ha.eq_or_lt with he | he
  · subst a
    simp
  exact Volume.ball_volume _ he

variable {ι : Type*} {S : Finset ι} {z : ι → Point 2} {r C : ℝ}
    {E : Set (Point 2)} {f : Point 2 → ℝ}

def clear (E : Set (Point 2)) (S : Finset ι) (z : ι → Point 2) (r : ℝ) :=
  {x | x ∈ E ∧ ∀ i ∈ S, r ≤ radius (x-z i)}

theorem clear_subset : clear E S z r ⊆ E := fun _ h => h.1

theorem clear_eq (E : Set (Point 2)) (S : Finset ι) (z : ι → Point 2) (r : ℝ) :
    clear E S z r = E \ ⋃ i ∈ S, ball (z i) r := by
  ext x
  simp [clear,ball,Set.mem_sdiff]

theorem measurable_clear (hE : MeasurableSet E) (S : Finset ι) (z : ι → Point 2) (r : ℝ) :
    MeasurableSet (clear E S z r) := by
  rw [clear_eq]
  exact hE.diff (MeasurableSet.biUnion S.countable_toSet fun _ _ => measurable_ball ..)

theorem lost (E : Set (Point 2)) (S : Finset ι) (z : ι → Point 2) (hr : 0 ≤ r) :
    volume (E \ clear E S z r) ≤ ENNReal.ofReal ((S.card:ℝ)*r^3*unitVolume) := by
  have hs : E \ clear E S z r ⊆ ⋃ i ∈ S, ball (z i) r := by
    rw [clear_eq]
    exact fun _ h => by_contradiction fun hx => h.2 ⟨h.1,hx⟩
  have h₁ (x : Point 2) : volume (ball x r) = ENNReal.ofReal (r^3*unitVolume) := by
    rw [← volume_ball x hr,measureReal_def,ENNReal.ofReal_toReal]
    rw [measure_ball]
    exact measure_ball_lt_top.ne
  refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
  simp only [h₁,Finset.sum_const,nsmul_eq_mul,mul_assoc,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

theorem omitted (hE : MeasurableSet E) (hf : IntegrableOn f E)
    (hr : 0 ≤ r) (hC : 0 ≤ C) (h : ∀ x ∈ E \ clear E S z r, |f x| ≤ C) :
    |(∫ x in E, f x) - ∫ x in clear E S z r, f x| ≤ (S.card:ℝ)*r^3*unitVolume*C := by
  have ht := lost E S z hr
  have h₀ := lt_of_le_of_lt ht ENNReal.ofReal_lt_top
  have hu := unitVolume_pos
  rw [← setIntegral_sdiff (measurable_clear hE S z r) hf clear_subset,← Real.norm_eq_abs]
  exact (norm_setIntegral_le_of_norm_le_const h₀
    (fun x hx => (Real.norm_eq_abs _).le.trans (h x hx))).trans
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right
        ((ENNReal.le_ofReal_iff_toReal_le h₀.ne (by positivity)).mp ht) hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region
end
