module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Single

/-! Moving the marked site to zero translates both the
source and its optical perturbation. All readings remain
in the original physical frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Phase

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Construction.Mesh
open Construction.Response.Cell (cube compact_cube cube_mass)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt site_measurable)

variable {z : Site} {x : Point 2} {L : ℝ}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)

def translate (F : Frame) (z : Site) (f : Point 2 → ℝ) := fun x => f (x+F.position z)

theorem field (F : Frame) (z : Site) (f : Point 2 → ℝ) :
    F.field f = shift z (F.field (translate F z f)) := by
  funext σ
  change (∫ x, f x * F.point x σ) = _
  rw [← integral_add_right_eq_self _ (F.position z)]
  simp only [F.point_shift]
  rfl

theorem insert (F : Frame) (u : ℝ) (z : Site) (f ω : Point 2 → ℝ) :
    F.insert u z f ω = shift z (F.insert u 0 (translate F z f) (translate F z ω)) := by
  have he : translate F z (F.removed u z f) = F.removed u 0 (translate F z f) := by
    funext x
    simp only [translate,Frame.removed,F.position_zero,add_sub_cancel_right,sub_zero]
  have hp : F.point (F.position z) = shift z (F.point 0) := by
    simpa only [zero_add] using F.point_shift 0 z
  simp only [Frame.insert,Frame.correction,F.position_zero,field F z (F.removed u z f),he,
    shift_zero,hp]
  have hx (g : Point 2 → ℝ) : translate F z g 0 = g (F.position z) := by simp [translate]
  rw [hx,hx]
  rfl

theorem mean (hν : IsFreeBoundaryState betaChi F.ν) (z : Site) (f : Point 2 → ℝ)
    {Y : Observable} (hy : Measurable Y) (hw : Measurable (F.weight (translate F z f))) :
    F.mean f (shift z Y) = F.mean (translate F z f) Y := by
  have he : F.weight f = shift z (F.weight (translate F z f)) := by
    unfold Frame.weight
    rw [field F z f]
    rfl
  unfold Frame.mean
  rw [he]
  exact congrArg₂ (· / ·) (Construction.Displacement.shift_mean hν (hy.mul hw) z)
    (Construction.Displacement.shift_mean hν hw z)

theorem one (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hW : Continuous W) (hk : HasCompactSupport W)
    (ho : Continuous ω) (u : ℝ) (z : Site) :
    F.one u z (F.source W ω) ω =
      F.one u 0 (F.source (translate F z W) (translate F z ω)) (translate F z ω) := by
  have hh := (continuous_id.add (continuous_const (y := F.position z)))
  obtain ⟨hw,hi,_⟩ := source_bounds hν hρ hA (hW.comp hh)
    (hk.comp_homeomorph (Homeomorph.addRight (F.position z))) (ho.comp hh)
    (continuous_const (y := (0:ℝ))) u 0
  rw [Frame.one,insert]
  exact mean hν z _ hi.1 hw.1

end Phase

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
