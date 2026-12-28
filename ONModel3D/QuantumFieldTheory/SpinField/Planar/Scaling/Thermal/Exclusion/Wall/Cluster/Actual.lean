module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

/-! Use the same finite-order single-box estimates as in the homogeneous
heating argument. The source contributes a free prediction bound and a
vanishing first moment. Only the three elementary thermal readings
require approximation in prediction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics
open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed.Construction (cubeWall)

variable {Ω ι : Type*} {l : Filter ι} {B K : ℕ} {n : ι → ℕ} {f : ι → Frame Ω}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest} {s : Set ℝ}

/-- The large thermal support may be fixed before choosing the charge
trial. No high-order bound on a heated correlation is an input. -/
theorem Source.actual (h : Source l B K n f)
    (hB : 8 < B) (hK : 256 ≤ K) (hn : Tendsto n l atTop)
    (ht : Current.BoundedTwist) (hg : ∀ᶠ i in l, Geometry (f i).pair B K (n i))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4)
    (hl : ∀ᶠ M : ℕ in atTop, ∃ k > 0, ∃ H ≥ (0 : ℝ), ∀ᶠ R in atTop,
      Thermal.Dose.Prediction.Local ν (Unit.T ν) M R 12 k (11/4) H)
    (ho : Prediction.One l (Unit.T ν) n) :
    Nonempty (Lattice l B K (Unit.T ν) n f) := by
  have hfree := free_unique hν (XY.freeState_free NonGaussian.Threshold.betaChi_pos.le)
  subst ν
  obtain ⟨C,hC,hcost⟩ := Prediction.pin ht
  have hc : ∀ᶠ r : ℕ in atTop, Stress.Fixed.Construction.WallGate.Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C :=
    (eventually_gt_atTop 0).mono fun r hr => hcost r hr
  obtain ⟨M,⟨k,hk,H,hH,hL⟩,hM⟩ := (hl.and (eventually_ge_atTop 1)).exists
  have h₁ := Thermal.Dose.Induction.twelve hν hS hp hs he hC hc hk hH
    (hL.mono fun _ h' => Cluster.local_unit hM h')
  obtain ⟨⟨E,hE,hlo⟩,k',hk',H',_,hL'⟩ := h₁
  obtain ⟨U,_,hu⟩ := Thermal.Dose.Prediction.single_unit hν hS hp hs he
  have hu' : ∀ᶠ i in l, Thermal.Dose.Prediction.Single (XY.freeState betaChi)
      (Unit.T (XY.freeState betaChi)) 1 (n i) 12 (11/4) U :=
    (hn.eventually (eventually_gt_atTop 0)).mono fun i hi => hu 1 (n i) 12 hi
  exact h.lattice hB hK hn ht hg (by decide : 0 < 12) (by norm_num : (0:ℝ) < 11/4)
    (by norm_num [Thermal.Dose.Forest.exponent]) hE hk'
    (hn.eventually hlo) (hn.eventually hL') hu' ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
