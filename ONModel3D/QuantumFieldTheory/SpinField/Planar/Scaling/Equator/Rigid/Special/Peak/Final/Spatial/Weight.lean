module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Spatial.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The transported test density has the same outer
normalization at every point of the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion
open Source.Lattice (Window direction outer)
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Spatial

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

open Source.Lattice (rawMoment rawCoefficient vector_limit)

theorem outer_fixed (t n : ℝ) (hs : 0 < s) (x : Point 2) (hu : 0 ≤ u) :
    outer t s n x u = outer t s n x 0 := by
  have ha := chartScale_pos t hs x
  have hh := (probe_normalization t hs x hu).trans
    (probe_normalization t hs x (le_refl 0)).symm
  exact congrArg (Source.Cap.window n (atPoint s x) * ·)
    (mul_right_cancel₀ (pow_ne_zero 3 ha.ne') (mul_right_cancel₀
      (inv_ne_zero (pow_ne_zero 6 ha.ne')) hh))

theorem coefficient {A : Type*} [TopologicalSpace A] {x : A → Point 2}
    (t : ℝ) (hs : 0 < s) (w : Window) (hx : Continuous x) (z : Point 2) :
    Continuous (fun a => rawCoefficient w t s (x a) z) := by
  refine continuous_const.mul (continuous_const.mul ?_)
  exact continuous_iff_continuousAt.mpr fun a => vector_limit
    (tendsto_const_nhds (x := t)) tendsto_const_nhds (hx.tendsto a) tendsto_const_nhds hs

theorem active {A : Type*} [TopologicalSpace A] [CompactSpace A] [FirstCountableTopology A]
    {x : A → Point 2} {u : A → ℝ} {n : ℝ} (t : ℝ) (hs : 0 < s)
    (hx : Continuous x) (hu : Continuous u) (hr : ∀ a, 0 ≤ u a)
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (hn : 0 ≤ n) (hh : 0 < h) (hd : h ≤ exp (-n)) :
    Continuous (fun a => outer t s n (x a) (u a) * rawMoment F w t s h (x a) (u a)) := by
  refine Continuity.weighted continuous_const continuous_const hx hu (fun _ => hs)
    hr hn hd ?_
  let Z := {a | h ≤ ‖atPoint s (x a)‖}
  have hc : IsClosed Z := isClosed_le continuous_const ((hx.const_smul (-√s)).norm)
  let _ : CompactSpace Z := isCompact_iff_compactSpace.mp hc.isCompact
  have ho : Continuous (fun a : Z => x a) := hx.comp continuous_subtypeVal
  obtain ⟨hl,hb⟩ := Continuity.geometry (continuous_const (y := t)) continuous_const ho
    (hu.comp continuous_subtypeVal) (fun _ => hs) hh (fun a => a.property)
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_finsetSum _ fun z _ => continuous_const.mul
    ((coefficient t hs w ho (F.position z)).mul (Continuity.response hν hρ hA
      (cut_smooth w.f).continuous (cut_compact hf) hl hb w.u w.v z))

end Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
