module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Space
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial

/-! The physical spatial translation of a projected word is represented
by applying the corresponding lattice displacement to its magnetic tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical MeasureTheory Filter StatisticalMechanics CenterPlane NonGaussian
open Axis.Purity.Insert (Grid)
open Equator.Loop.Time
open Light.Ultra (sections vector)
open Light.Plane (family nested_le toWhole)
open Planar.Recovery.Plane (Realization project)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone (spatial_project bulkTranslate_ae)
open Planar.Recovery.Plane.Cone.Position (ride ride_apply offset motion_vector)
open Planar.Recovery.Plane.Cone.Physical (translation translation_plane embed_shift)
open Planar.Recovery.Plane.Sheet.Mirror.Time (Bounded observe bounded_memLp)
open UniqueCFT.Geometry.Pulse (plane)

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}

private theorem shifted_observe (hν : IsFreeBoundaryState betaChi ν) {d : Site} (hd : d 0 = 0)
    {F : SpinConfiguration 2 → ℂ} (hF : Measurable F) (hb : Bounded F) :
    Planar.Recovery.Plane.Cone.spatial hν d hd (observe ν F hF hb) =
      observe ν (F ∘ shift d) (hF.comp (continuous_shift d).measurable) (hb.comp _) := by
  unfold Planar.Recovery.Plane.Sheet.Mirror.Time.observe Planar.Recovery.Plane.Sheet.Mirror.Time.project
  rw [spatial_project]
  apply congrArg
  apply Lp.ext
  refine (bulkTranslate_ae hν d _).trans ?_
  exact ((Thermal.Bond.shift_preserves hν d).quasiMeasurePreserving.ae_eq_comp
    (bounded_memLp ν hF hb).coeFn_toLp).trans (MemLp.coeFn_toLp _).symm

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (g : Grid hν U t)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π X (sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))

local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)

theorem shifted_lift (z : ℂ) (l : Fin m → Fin 2) {f : Fin m → RealTest}
    (hc : ∀ j, HasCompactSupport ⇑(f j)) (hp : ∀ j x, x ∈ tsupport ⇑(f j) → 0 < x 0)
    {u : Lp ℂ 2 g.Q.toMeasure} (hu : ⇑u =ᵐ[g.Q.toMeasure] evaluate (tests l f)) :
    ∃ ξ : sections (family ν), vector U ξ = toWhole hν hW g.tends (R₀ (0,z) (J₀ (project g.Q u))) ∧
      ∀ i, ξ.val i = observe ν (reading g z l f i)
        ((reading_future g l hc hp z i).mono (observed_le 2 _) le_rfl) (reading_bound g l hc z i) := by
  obtain ⟨η, hη, he⟩ := lifted g hW r hn (tests l f) hu
  refine ⟨ride hν (offset t z) η, ?_, ?_⟩
  · have hplace : place (0,z) = plane z := by simp [place]
    rw [← motion_vector, hη, travel_apply, hplace, translation_plane, embed_shift]
    rfl
  · intro i
    rw [ride_apply, he i ((test_future g l hc hp i).mono (observed_le 2 _) le_rfl) (test_bound g l hc i)]
    exact shifted_observe hν (step_zero t z i) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
