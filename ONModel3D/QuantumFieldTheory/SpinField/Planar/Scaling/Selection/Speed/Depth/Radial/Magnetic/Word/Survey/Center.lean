module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Hidden

/-! Replace only the hidden interior by independent letters. The
annular probability and the separation smallness outside the center
stay unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open MeasureTheory ProbabilityTheory
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (outer extra glue extract split_weight)
open Recovery.Letter (Word Sensor)
open UniqueCFT.Report (Law)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability)
open scoped Classical ProbabilityTheory

variable {A : Type} [Fintype A] {a : Site} {r n l : ℕ}
    (Q : Sensor A a r) (b : Law A)

def neutral (l : ℕ) : Sensor A a r where
  read σ v := if v ∈ box l then b else Q.read σ v
  measurable v x := by
    by_cases hv : v ∈ box l
    · simp only [ite_eq_left hv]
      exact measurable_const
    simp only [ite_eq_right hv]
    exact Q.measurable _ _
  support v x := by
    intro σ τ h
    by_cases hv : v ∈ box l
    · simp only [ite_eq_left hv]
    simp only [ite_eq_right hv]
    exact Q.support v x h

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def filler (l : ℕ) : Measure (Word A l) :=
  finiteLaw (Law.array fun _ : ↥(box l) => b).mass

instance filler_probability (l : ℕ) : IsProbabilityMeasure (filler b l) :=
  finiteLaw_probability (fun v => ((Law.array fun _ : ↥(box l) => b).positive v).le)
    (Law.array fun _ : ↥(box l) => b).total

theorem filler_mass (v : Word A l) :
    (filler b l).real {v} = (Law.array fun _ : ↥(box l) => b).mass v := by
  simp [measureReal_def,filler,finiteLaw,Set.indicator,
    ((Law.array fun _ : ↥(box l) => b).positive v).le]

theorem neutral_weight (h : l ≤ n) (v : Word A n) (σ : SpinConfiguration 2) :
    (neutral Q b l).weight v σ =
      (Recovery.Layer.Band.Tree.panel Q (outer l n) σ).mass (extra l v) *
        (filler b l).real {extract h v} := by
  rw [← split_weight (neutral Q b l) h, filler_mass]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [neutral,ite_eq_right (Finset.mem_sdiff.mp j.property).2]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [neutral,ite_eq_left j.property]

theorem neutral_small (n : ℕ) : Q.Small n (domain n) 1 :=
  fun v _ => (le_abs_self _).trans ((Q.average_test n v).mean _)

theorem neutral_active {δ : ℝ} (h : Q.Small n (domain n) δ) (l : ℕ) :
    (neutral Q b l).Small n (domain n \ box (l+3)) δ :=
  Ring.active h (fun _ _ hv => (ite_eq_right hv).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
