module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Translation
import Mathlib.Tactic.FinCases

/-! Conjugation by a physical spatial translation agrees with moving all
marks by one lattice period and taking the physical limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open Recovery.Plane.Cone.Position (transport motion_vector ride displacement offset halfSteps)
open Recovery.Plane.Cone.Physical (translation translation_plane embed_shift)
open Selection.Network.Eliminate.Origin.Cap.Traction (slide)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

namespace Grid

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))
local notation "R" => Radial.travel (translation hν hW g.tends)
local notation "J" => toWhole hν hW g.tends

private theorem travel_vector (z : ℂ) {x : H} {ξ : sections (family ν)} (hx : vector U ξ = J x) :
    vector U (ride hν (offset t z) ξ) = J (R (0,z) x) := by
  rw [Radial.travel_apply,Radial.place,zero_smul,zero_add,translation_plane,embed_shift,
    displacement,← hx,motion_vector]

private theorem aligned_pair {w L a : ℝ} {Z : Table} {k : Fin 3} (hk : k ≠ 0)
    (hw : 0 < w) (hL : 0 < L) (ha : 16*L < a)
    (hZ : Z ∈ Clean (ball 0 L)) (hY : slide k w Z ∈ Clean (ball 0 L)) (x y : H) :
    ⟪R (w • Radial.arrow k) x,
      g.op hW (g.aligned w) (slide k w Z) a a (R (w • Radial.arrow k) y)⟫_ℂ =
      ⟪x,g.op hW (g.aligned w) Z a a y⟫_ℂ := by
  let z := w • (Radial.arrow k).2
  have he : w • Radial.arrow k = (0,z) := by
    refine Prod.ext ?_ rfl
    fin_cases k
    · exact (hk rfl).elim
    all_goals simp [Radial.arrow]
  rw [he]
  obtain ⟨ξ,hξ⟩ := vector_surjective U (n := fun i => ⌊t i⌋₊) (E := family ν)
    (tendsto_nat_floor_atTop.comp g.tends) (J x)
  obtain ⟨η,hη⟩ := vector_surjective U (n := fun i => ⌊t i⌋₊) (E := family ν)
    (tendsto_nat_floor_atTop.comp g.tends) (J y)
  have hp := g.follows_aligned hw
  have h₁ := limit_inner hν hW g.tends (g.tame hp hL.le hY ha ha)
    (g.travel_vector hW z hξ) (g.travel_vector hW z hη)
  have h₂ := limit_inner hν hW g.tends (g.tame hp hL.le hZ ha ha) hξ hη
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (.of_forall fun i => ?_)
  have hread : g.read (g.aligned w) (slide k w Z) i =
      g.read (g.aligned w) Z i ∘ StatisticalMechanics.shift (Equator.Plane.place (offset t z i)) := by
    rw [show Equator.Plane.place (offset t z i) = _ from advance_plane hw t i hk]
    exact g.aligned_slide hw i k Z
  exact transport_pair hν (g.bounded _ _ i) (g.bounded _ _ i) _ hread _ _ _ _

theorem aligned_space {w L a : ℝ} {Z : Table} {k : Fin 3} (hk : k ≠ 0)
    (hw : 0 < w) (hL : 0 < L) (ha : 16*L < a)
    (hZ : Z ∈ Clean (ball 0 L)) (hY : slide k w Z ∈ Clean (ball 0 L)) (x y : H) :
    ⟪x,g.op hW (g.aligned w) (slide k w Z) a a y⟫_ℂ =
      ⟪R (-(w • Radial.arrow k)) x,
        g.op hW (g.aligned w) Z a a (R (-(w • Radial.arrow k)) y)⟫_ℂ := by
  let p := w • Radial.arrow k
  have h (v : H) : R p (R (-p) v) = v := by
    have e := DFunLike.congr_fun ((Radial.travel_shift (translation hν hW g.tends)).add p (-p)) v
    rw [add_neg_cancel,(Radial.travel_shift _).zero] at e
    exact e.symm
  rw [← g.aligned_pair hW hk hw hL ha hZ hY,h,h]

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
