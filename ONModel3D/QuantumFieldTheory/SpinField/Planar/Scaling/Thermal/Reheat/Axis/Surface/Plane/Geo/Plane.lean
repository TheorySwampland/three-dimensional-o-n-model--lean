module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Geo.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Geo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm.Rigid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Definition

/-! Combine the affine symmetries with the split thermal net.
The rigid planar action transports the enlargement comparison
to the spacetime section at time zero. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open Light.Plane (nested nested_le)
open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse (planeNet RailMotion)
open UniqueCFT.Entropy.Sweep (PlanarRigid)
open Equator.Rigid.Special.Axis.MagneticNet.Disk (planar_rigid)

open Set UniqueCFT.Geometry.Wedge UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable)

variable {χ : ℕ → Band} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {ht : Tendsto t U atTop}

local notation "v₀" => nested_le U hW
local notation "Ω" => origin χ v₀ ht
local notation "N" => localNet χ v₀ ht
local notation "H" => Hilbert χ v₀ ht
local notation "T" => Cone.Physical.translation χ hW ht
local notation "C" => time χ v₀ ht

theorem geometry (P : Physical.Frame Ω N T C) (K : Kinematics P.model) (ha : Light.Symmetry.Ambient Ω N)
    (hs : TopologicalSpace.SeparableSpace H) (hx : Duality.ExteriorTest χ v₀ ht)
    (he : PlanarRigid Ω N → Enlargement χ Ω N t (nested U W)) :
    Nonempty (Geo χ t U (nested U W) P.model) := by
  let : TopologicalSpace.SeparableSpace H := hs
  let : Nontrivial H :=
    ⟨Ω,0,norm_ne_zero_iff.mp (ha.norm.trans_ne one_ne_zero)⟩
  let R : RailMotion P.model.net P.model.vacuum 0 :=
    (Speed.Symmetry.reflection χ hW ht).rail P.generated
  have hr : PlanarRigid P.model.vacuum (planeNet P.model.net) :=
    planar_rigid K R P.covariant P.vacuum
  have hr₀ : PlanarRigid Ω N := by
    intro a v
    obtain ⟨V,hV,hi⟩ := hr a v
    refine ⟨V,hV,fun D hD hb => ?_⟩
    have hD' : IsOpen ((fun z => rotation a z - v) ⁻¹' D) :=
      hD.preimage ((rotation a).continuous.sub continuous_const)
    rw [← P.section_eq hD,← P.section_eq hD']
    exact hi D hD hb
  have hm (E : Set ℂ) (ho : IsOpen E) (hb : Bornology.IsBounded E) :
      Approximable (N E) := by
    refine Lower.Borchers.approximable P.generated ?_ E ho hb
    intro D F hd hD hf hF hi
    obtain ⟨e,h⟩ := ha.spatial hd hD hf hF hi
    exact Lower.Splitting.approximable_split e h le_rfl le_rfl
  refine ⟨⟨v₀,ht,K,T,P.covariant,P.vacuum,R,
    Lower.Surface.plane_local P.model.locality P.compatible P.outer hm,hr,
    P.plane_compatible,P.plane_outer,realize χ v₀ ht,realize_origin χ v₀ ht,?_,?_⟩⟩
  · intro A hA hw Q hQ hfit
    rw [P.section_eq hA]
    exact hx.margin hA hw hQ hfit
  · intro ω hω A B X Y hA hB hX hx hY hy hAX hBY hd
    rw [P.section_eq hX,P.section_eq hY]
    exact he hr₀ ω hω hA hB hX hx hY hy hAX hBY hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
