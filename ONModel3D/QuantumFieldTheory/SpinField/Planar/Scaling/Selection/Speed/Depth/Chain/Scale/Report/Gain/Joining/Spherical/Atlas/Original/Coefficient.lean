module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Physical
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Group the original graph contribution by the number of occupied
sites, with no multiplicity from the order of those sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original

open Network.Flow.Slot (Local)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)
    (s : Resolution) (m : ℕ) (S : Finset (Fin (s.count m)))

local notation "K" => normalizedKernel Q

open Equator.Rigid (normalizedLaw)
open Column (Selected)
variable (sp : Spectrum Q Δ) (hη : 0 < η.val)
    {t : Column.Kit X.F u Δ η} (c : Selected X t) (x : Fin (s.count m) → low Q Δ p)

def contribution (S : Finset (Fin (s.count m))) :=
  N.eval _ (Experiment.product (fun i : S => c.injection Δ (x i))) (initialTable X s m S sp hη)

def coefficient (n : ℕ) := ∑ S ∈ powersetCard n univ, contribution X s m sp hη c x S

theorem scales (r : ℝ) :
    contribution X s m sp hη c (r • x) S =
      r^S.card * contribution X s m sp hη c x S := by
  unfold contribution
  simp only [Pi.smul_apply,map_smul]
  rw [Experiment.product.map_smul_univ (fun _ => r)
    (fun i : S => c.injection Δ (x i)),prod_const,card_univ,Fintype.card_coe,map_smul,
    _root_.smul_apply,smul_eq_mul]

theorem sums (r : ℝ) :
    HasSum (fun n => r^n * coefficient X s m sp hη c x n)
      (((c.instrument s sp.system.normalized).grid m).polynomial (normalizedLaw Q)
        (c.coordinates s m (r • x))) := by
  rw [← polynomial X s m sp hη c,Selected.initial,sum_powerset]
  have hs : ∀ n ∉ range ((univ : Finset (Fin (s.count m))).card + 1),
      r^n * coefficient X s m sp hη c x n = 0 := by
    intro n hn
    have hlt := Nat.le_of_not_gt (mt mem_range.mpr hn)
    rw [coefficient,powersetCard_eq_empty.mpr (show (univ : Finset (Fin (s.count m))).card < n
      from hlt),sum_empty,mul_zero]
  convert hasSum_sum_of_ne_finset_zero hs using 1
  case convert_2 => infer_instance
  symm
  refine sum_congr rfl fun n _ => ?_
  rw [coefficient,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [← (mem_powersetCard.mp hS).2]
  exact (scales X s m S sp hη c x r).symm

end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
