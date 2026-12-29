module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Mirror.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost.Start
import UniqueCFT.Geometry.Pulse.Frame

/-! Covariance on every open region from the invariant operators
on tilted wedges. Exterior propagation takes place only on a
horizontal plane, where the physical split property is available. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory Set StatisticalMechanics Metric
open NonGaussian (betaChi)
open Equator.Loop.Time
open Equator.Plane.Bridge (Config)
open Light.Plane (nested_le origin localNet Hilbert)
open Recovery.Plane.Cone.Physical (translation translation_vacuum)
open QFTInfra.Foundation.Minkowski
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Pulse (reflect_twice continuous_reflect)
open UniqueCFT.Entropy.Notch (Compatible)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "H" => Hilbert hν (nested_le U hW) (ht.mono_left hu)
local notation "G" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => translation hν hW (ht.mono_left hu)

theorem physical_open {D : Subgroup (Motion H)}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (Set.range fun u : D => u.val x)))
    (hΩ : ∀ u : D, u.val Ω = Ω)
    (hm : ∀ u : D, ∀ A, IsOpen A → conjugate u.val (N A) ≤ N A)
    (hfixed : ∀ r > 0, ∀ p L (hL : IsProperOrthochronous L) (Y : H →L[ℂ] H),
      let B := boostAt (G).vacuum ((G).net.cut 0) r
      (Y ∈ (G).net.alg (wedge p L hL) ∧ ∀ u : D, u.val.conjStarAlgEquiv Y = Y) ↔
      (B.conjStarAlgEquiv Y ∈ (G).net.alg (boost r '' wedge p L hL) ∧
        ∀ u : D, u.val.conjStarAlgEquiv (B.conjStarAlgEquiv Y) = B.conjStarAlgEquiv Y))
    (hreflect : ∀ p L (hL : IsProperOrthochronous L), ∀ Y ∈ (G).net.alg (wedge p L hL),
      (∀ u : D, u.val.conjStarAlgEquiv Y = Y) →
        (mirror (G).base).push Y ∈ (G).net.alg (reflect ⁻¹' wedge p L hL)) :
    (∀ r > 0, ∀ O, IsOpen O →
      conjugate (boostAt (G).vacuum ((G).net.cut 0) r) ((G).net.alg O) =
        (G).net.alg (boost r '' O)) ∧
    ∀ O, IsOpen O → (mirror (G).base).image ((G).net.alg O) = (G).net.alg (reflect ⁻¹' O) := by
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  have hc : Compatible N (G).net := Lower.Surface.open_compatible T g.generation.generated
  have hT : (T).Covariant (G).net.alg := g.covariant
  have hmove := Null.translate hT (translation_vacuum hν hW (ht.mono_left hu))
    (Null.spectrum hν hW (ht.mono_left hu))
  let B := boostAt (G).vacuum ((G).net.cut 0)
  have hb (r : ℝ) (hr : 0 < r) (O : Set Point) (ho : IsOpen O) :
      conjugate (B r) ((G).net.alg O) ≤ (G).net.alg (boost r '' O) := by
    refine Boost.image_le_of_basis (G).net T hT (B r) hr (hmove.1 r hr) ?_ O ho
    intro d R hd' hR
    refine Charge.localize_disk hν hS ha hl hn hu hW ht he hd hcompact hΩ hm hd' hR
      (boost_start hc hT hr d (hmove.1 r hr)) ?_
    intro x hx
    exact fixed_patch G D hr (B r) (hfixed r hr) hd' hx
  let C := mirror (G).base
  have hj (O : Set Point) (ho : IsOpen O) :
      C.image ((G).net.alg O) ≤ (G).net.alg (reflect ⁻¹' O) := by
    refine Mirror.image_le_of_basis G T hT hmove.2 ?_ O ho
    intro d R hd' hR
    refine Charge.localize_disk hν hS ha hl hn hu hW ht he hd hcompact hΩ hm hd' hR
      (mirror_start hc hT d hmove.2) ?_
    intro x hx
    exact Mirror.fixed_patch G D hreflect hd' hx
  constructor
  · intro r hr O ho
    have hbi : B r⁻¹ = (B r)⁻¹ := by
      dsimp only [B]
      rw [boostAt_eq (G).base,boostAt_eq (G).base,Real.log_inv,unitary_neg]
    have he := hb _ (inv_pos.mpr hr) _ (Turn.isOpen_boost_image hr ho)
    rw [hbi,conjugate_le,inv_inv,Set.image_image] at he
    simp only [boost_inv hr,Set.image_id'] at he
    exact le_antisymm (hb r hr O ho) he
  · intro O ho
    have he := C.image_mono (hj _ (ho.preimage continuous_reflect))
    rw [Set.preimage_preimage,show (fun x => reflect (reflect x)) = id from funext reflect_twice,
      Set.preimage_id,C.image_twice] at he
    exact le_antisymm (hj O ho) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
