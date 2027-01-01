module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Symmetry.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Symmetry.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Give every exterior spherical cell its own lattice label away from the central box. The extra labels carry no geometric meaning. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference
open Spherical.Atlas (Resolution number origin embed turn)
open Recovery.Letter.Restart.Symmetry (Group3 point point_linear)
open Translation.Placement (Beyond)
open scoped Classical Topology

namespace Domain

variable {n N : ℕ} {R : Resolution} {d : Spacing}
    {i j : Fin (R.count n)}

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def label {q : ℕ} (N : ℕ) (i : Fin q) : Site := fun _ => (N : ℤ)+i.val+1

theorem outside {q : ℕ} (N : ℕ) (i : Fin q) : label N i ∉ box N := by
  intro h
  have hi := (box_mem_iff _ _).mp h 0
  unfold label at hi
  omega

theorem bounded {q : ℕ} (N : ℕ) (i : Fin q) : label N i ∈ box (N+q) := by
  rw [box_mem_iff]
  intro k
  unfold label
  omega

theorem labels (R : Resolution) (n N : ℕ) : Function.Injective (label (q := R.count n) N) := by
  intro i j h
  have hi := congrFun h 0
  unfold label at hi
  exact Fin.ext (by omega)

def index (R : Resolution) (n N : ℕ) : Site → Fin (R.count n) := by
  have h : 0 < R.count n := by
    have := R.width_pos n
    unfold Resolution.count Spherical.Atlas.count
    positivity
  have : Nonempty (Fin (R.count n)) := ⟨⟨0,h⟩⟩
  exact Function.invFun (label (q := R.count n) N)

theorem recover (N : ℕ) (i : Fin (R.count n)) : index R n N (label N i) = i := by
  have : Nonempty (Fin (R.count n)) := ⟨i⟩
  unfold index
  exact Function.leftInverse_invFun (labels R n N) i

def zone (R : Resolution) (n N : ℕ) (d : Spacing) : Finset Site :=
  box N ∪ (Finset.univ.filter fun i => Beyond R n N i d origin).image (label N)

theorem central (R : Resolution) (n N : ℕ) (d : Spacing) : box N ⊆ zone R n N d :=
  Finset.subset_union_left

theorem included (h : Beyond R n N i d origin) : label N i ∈ zone R n N d :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem decode {z : Site} (hz : z ∈ zone R n N d) (hu : z ∉ box N) :
    label N (index R n N z) = z ∧ Beyond R n N (index R n N z) d origin := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hz).resolve_left hu)
  rw [recover]
  exact ⟨rfl,(Finset.mem_filter.mp hi).2⟩

end Domain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
