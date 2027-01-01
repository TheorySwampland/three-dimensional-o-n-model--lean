module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Data
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A true prediction about the physical leg stays inside the unobserved core after the common lattice center has been rounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore

set_option maxHeartbeats 1500000

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Reference Recovery.Letter
open Recovery.Letter.Restart (Repeated)
open Block (width width_pos center region)
open TreeJet (Kernel)
open TreeJet.Layout (Room diameter bias)
open TreeJet.Elevation (height)
open Recovery.Layer.Band.Tree (combine iterate)
open Real Finset Filter
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n₀ L r : ℕ} {p x y : Site} {a : Signal.Mark} {ρ q : Spacing}
    {C D δ η : ℝ}
local notation "z" => center 0 L (Prod.fst a)
local notation "t" => diameter ρ a
local notation "wall" => (diameter ρ a * width L)
local notation "ring" => TreeJet.Layout.sensor m N ρ j a

theorem origin_local (hν : IsFreeBoundaryState betaChi ν) (q : Spacing) (i : Fin 2) (r : ℕ) :
    DependsOn (TreeJet.Thick.origin hν q i) (box r : Set Site) := by
  intro σ τ he
  simp only [TreeJet.Thick.origin,Pi.smul_apply,Magnet.spinAt,he 0 (WallGate.origin_mem _)]

theorem hidden (h : Room m j d) (hd : 320 ≤ d)
    (hy : dist (center 0 L p) y ≤ 10*(width L:ℝ))
    (hx : x ∈ box (height L d)) :
    x ∈ region (bias m j d L p y) (combine (TreeJet.Layout.cell m j d) L)
      (box (TreeJet.Layout.reach m j d/2)) := by
  have he : x+y ∈ region 0 L (TreeJet.Layout.inner m j d p) := by
    apply Block.mem_region.mpr
    apply h.within
    have hw : (0:ℝ) < width L := Nat.cast_pos.mpr (width_pos L)
    apply (mul_le_mul_iff_right₀ hw).mp
    rw [← Block.center_dist 0 L]
    have ht := Block.tile_dist (Block.index_mem 0 L (x+y))
    have hx' := mem_box_norm.mp hx
    rw [height,Nat.cast_mul] at hx'
    have h₁ : (320:ℝ) ≤ d := by exact_mod_cast hd
    have h₂ : (16:ℝ)*(↑(d/16:ℕ):ℝ) ≤ d := by exact_mod_cast (by omega : 16*(d/16) ≤ d)
    have h₃ : (L:ℝ) ≤ width L := Nat.cast_le.mpr (by unfold width; omega)
    have hr := dist_triangle (x+y) y (center 0 L p)
    rw [dist_eq_norm (x+y) y,add_sub_cancel_right,dist_comm y] at hr
    have hv := dist_triangle (center 0 L (Block.index 0 L (x+y))) (x+y) (center 0 L p)
    rw [dist_comm _ (x+y)] at hv
    linarith only [hx',h₃,ht,hv,hr,hy,mul_le_mul_of_nonneg_right h₁ hw.le,
      mul_le_mul_of_nonneg_right h₂ hw.le]
  simpa only [add_sub_cancel_right] using TreeJet.Layout.lifted (y := y) (n :=
    TreeJet.Layout.reach m j d/2) |>.mpr he

theorem present (h : Layout.Placed m N j t a.1)
    (hy : dist z y ≤ 10*(width L:ℝ)) (hν : IsFreeBoundaryState betaChi ν) (q : Spacing) :
    DependsOn (predict (height L t) (TreeJet.Thick.origin hν q a.2.2))
      (region (bias m (j^N) t L a.1 y)
        (combine (TreeJet.Layout.cell m (j^N) t) L)
        (box (TreeJet.Layout.reach m (j^N) t/2)) : Set Site) := by
  have hh := wall_dependsOn (show 0 < height L t from (by
    have := strength (large h) L; omega))
    (TreeJet.Thick.origin_bounded hν q a.2.2).1 (origin_local hν q a.2.2 _)
  exact hh.mono fun _ hx => hidden h.room (large h) hy (Finset.mem_sdiff.mp hx).1

theorem equality (X Y : Observable) (hr : r ≤ d) (hx : IsBoundedObservable X)
    (hy : IsBoundedObservable Y) (μ : ProbabilityMeasure Ω) :
    wallReading μ (Y-X) d = wallReading μ (Y-predict r X) d := by
  refine integral_congr_ae (.of_forall fun σ => congrArg abs ?_)
  let b := updateLaw betaChi (box (d-1)) σ
  change (∫ τ, (Y-X) τ ∂b.toMeasure) = (∫ τ, (Y-predict r X) τ ∂b.toMeasure)
  have hb : IsBoundedObservable (predict r X) := hx.gibbsAverage _
  rw [integral_sub' (hy.integrable b) (hx.integrable b),
    integral_sub' (hy.integrable b) (hb.integrable b)]
  exact congrArg (fun v => (∫ τ, Y τ ∂b.toMeasure) - v)
    (congrFun (TreeJet.Elevation.tower hx hr) σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
