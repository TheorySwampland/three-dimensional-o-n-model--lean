module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Tail.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Tail.Converge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Pair.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Priced
import Mathlib.Tactic.Linarith

/-! The fixed smooth insertions and all remaining bounded records are
exterior to the one annulus used for replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter Finset
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (Kernel UnitTwoPoint radius)
open Network.Diagram (radius_triangle radius_distance_comm)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le info_mono)
open Letter.Packet.Field.Annulus (band within beyond pair)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second word mix)
open Meet.Calibration (normalized enlarge)
open Product (Markov Placement physical)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C L B σ ℓ : ℝ} {K : Kernel 2} {G : Reference.Source}
    {A I : Type} [Fintype A] {W : Reader (A × Tag.Bits)}
    {m g : ℕ} {a : I → Signal.Mark} {z : I → Point 2} {D u : I → ℝ}
    {i j : I} {S : Finset I} {ψ : RealTest} {Q : FieldLaw 2}

variable (s : Spherical.Data μ K δ) (hg : Reference.Generates G μ)
    (h : Placement m g a z unit)

def ordinary (ψ : RealTest) (δ : ℝ) (a : I → Signal.Mark) (z : I → Point 2)
    (D : I → ℝ) (i : I) (n : ℕ) :=
  smooth ψ δ (D i) (z i) (zoom n) (a i).2.2

def bounded (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (δ ℓ : ℝ) (m g : ℕ)
    (a : I → Signal.Mark) (z : I → Point 2) (D : I → ℝ) (i : I) (n : ℕ) :=
  physical μ W δ ℓ m g a z D (zoom n) i

include h in
theorem apart_sites (hi : i ≠ j) :
    scale m g (a i)+scale m g (a j) ≤ radius (center (a i)-center (a j)) := by
  linarith! only [h.apart i j hi,h.large i,h.large j]

include h in
theorem center_near (i : I) : 8 * radius (z i - center (a i)) ≤ scale m g (a i) := by
  linarith! only [h.rounded i,h.large i]

include h in
theorem ordinary_local (hψ : Pack.Probe Q ψ) (δ : ℝ) (D : I → ℝ) (i : I) (n : ℕ) :
    Measurable[info (within (center (a i)) (scale m g (a i)))]
      (ordinary ψ δ a z D i n) :=
  local_smooth hψ ((mul_le_of_le_one_right (by norm_num) (zoom_small n)).trans (h.large i))
    (center_near h i) _ _ _

include h in
theorem fixed_exterior [Fintype I] [DecidableEq I] (hψ : Pack.Probe Q ψ) (δ : ℝ) (D : I → ℝ)
    (t : I → ℕ) (i : I) (S : Finset I) :
    Measurable[info (beyond (center (a i)) (scale m g (a i)))]
      (fixed (ordinary ψ δ a z D) (insert i S) t) := by
  let _ : MeasurableSpace (Field 2) := info (beyond (center (a i)) (scale m g (a i)))
  refine Finset.measurable_prod _ fun j hj => ?_
  have hi : j ≠ i := fun e => (mem_sdiff.mp hj).2 (mem_insert.mpr (.inl e))
  exact (ordinary_local h hψ δ D j (t j)).mono
    (info_mono (disjoint_exterior (apart_sites h hi)).1) le_rfl

include h in
theorem moving_exterior (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (δ ℓ : ℝ)
    (D : I → ℝ) (n : ℕ) (hi : i ∉ S) :
    Measurable[info (beyond (center (a i)) (scale m g (a i)))]
      (moving (bounded μ W δ ℓ m g a z D) S n) := by
  let _ : MeasurableSpace (Field 2) := info (beyond (center (a i)) (scale m g (a i)))
  refine Finset.measurable_prod _ fun j hj => ?_
  have hi' : j ≠ i := fun e => hi (e ▸ hj)
  have hb : Measurable[info (band (center (a j)) (scale m g (a j)))]
      (bounded μ W δ ℓ m g a z D j n) :=
    measurable_const.mul stronglyMeasurable_condExp.measurable
  exact hb.mono (info_mono (disjoint_exterior (apart_sites h hi')).2) le_rfl

include s in
theorem fixed_powers [Fintype I] [DecidableEq I] (ψ : RealTest) (a : I → Signal.Mark) (z : I → Point 2) (D : I → ℝ)
    (S : Finset I) (t : I → ℕ) :
    Powers μ.toMeasure (fixed (ordinary ψ δ a z D) S t) :=
  Powers.prod (fun _ _ => smooth_powers s _ _ _ _ _)

theorem bounded_mem (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (δ ℓ : ℝ)
    (m g : ℕ) (a : I → Signal.Mark) (z : I → Point 2) (D : I → ℝ) (i : I) (n : ℕ) :
    MemLp (bounded μ W δ ℓ m g a z D i n) 2 μ.toMeasure :=
  (shadow_mem (motif_mem _ _ _ _ _)).const_smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
