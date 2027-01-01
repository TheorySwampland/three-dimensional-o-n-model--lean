module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Limit
import Mathlib.Tactic.Positivity

/-! Use the finite positive-field comparison for arbitrary compact site coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

open Probe.Box (axial axial_mono axial_eq pair)

theorem atSite_eq (hi : i ∈ Λ) : atSite Λ i = Pi.single (⟨i,hi⟩ : ↥Λ) 1 := by
  funext j
  simp [atSite,Pi.single_apply,Subtype.ext_iff,eq_comm]

theorem single (hi : i ∈ Λ) (a : Site → ℝ) :
    axial (restrict Λ a) (atSite Λ i) =
      LeeYang.mean (Current.Twist.action Λ (restrict Λ a))
        (fun σ => (σ (⟨i,hi⟩ : ↥Λ)).val 0) := by
  rw [axial_eq,atSite_eq hi]
  simp [Pi.single_apply,ite_mul]

theorem mono (hν : IsFreeBoundaryState betaChi ν) (ha : Local a) (hb : Local b)
    (h : 0 ≤ a) (he : a ≤ b) (i : Site) :
    reading ν a i ≤ reading ν b i :=
  le_of_tendsto_of_tendsto' (limit hν ha i) (limit hν hb i) fun Λ =>
    axial_mono (fun j => h j.val) (fun j => he j.val) (atSite_pos Λ i)

theorem zero (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Site)
    (hν : IsFreeBoundaryState betaChi ν) : reading ν 0 i = 0 := by
  have hz : Local (0 : Site → ℝ) := ⟨∅,fun _ _ => rfl⟩
  apply tendsto_nhds_unique (limit hν hz i)
  refine tendsto_const_nhds.congr' (.of_forall fun Λ => ?_)
  dsimp only
  rw [Probe.Box.ward,Probe.Box.pair_eq]
  simp [restrict]

theorem nonneg (hν : IsFreeBoundaryState betaChi ν) (ha : Local a) (h : 0 ≤ a) (i : Site) :
    0 ≤ reading ν a i :=
  (zero ν i hν).ge.trans (mono hν ⟨∅,fun _ _ => rfl⟩ ha le_rfl h i)

def scale (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) :=
  ((width t:ℝ)^3)⁻¹ * (amp ν t)⁻¹

theorem scale_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) :
    0 < scale ν t := by
  have hi := width_pos t
  have hp := amp_pos ν t
  unfold scale
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
