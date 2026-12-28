module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Pin.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Transport.Grid

/-! The uniform cylinder twist controls interior and exterior sources
on cubes. For the inner estimate the six face bounds are added. For
the exterior estimate 125 translated cubes cover the inner wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open XY.Current (internalBonds mem_internal)

open Filter

theorem uniformCross_inner_of_boundedTwist (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r →
      UniformCross (box (4*r)) (box r) (cubeWall (4*r)) C := by
  obtain ⟨C,hC,hbound⟩ := h
  refine ⟨6*C,by positivity,fun r hr => uniformCross_wall (by omega) ?_⟩
  intro t ht
  exact (latticeCross_front hr t ht).trans (hbound r (by omega))

/-- The exterior source may be arbitrarily far away and the finite
volume may have holes in the intervening annulus. -/
theorem uniformCross_of_boundedTwist (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R → ∀ c : Site, ∀ Λ S T : Finset Site,
      (∀ x ∈ S, ‖x - c‖ ≤ (2 : ℝ) * R) →
      (∀ x ∈ T, (10 : ℝ) * R ≤ ‖x - c‖) → UniformCross Λ S T C := by
  obtain ⟨C,hC,hbound⟩ := uniformCross_inner_of_boundedTwist h
  refine ⟨C,hC,?_⟩
  intro R hR c Λ S T hS hT
  refine uniformCross_exterior (by omega : 1 ≤ 2*R) (hbound _ (by omega)) c Λ S T ?_ ?_
  · intro x hx
    simpa [Critical.mem_box_norm] using hS x hx
  · intro x hx hm
    have ha := Critical.mem_box_norm.mp hm
    have hb := hT x hx
    have hc : (1 : ℝ) ≤ R := by exact_mod_cast hR
    push_cast at ha
    linarith

theorem uniformCross_annulus {r : ℕ} (hr : 1 ≤ r) {C : ℝ}
    (h : UniformCross (box (4*r)) (box r) (cubeWall (4*r)) C)
    (D S : Finset Site) (hS : ∀ x ∈ S, x ∉ box (8*r)) :
    UniformCross D S (cubeWall (4*r+1)) (125 * C) := by
  let U (k : Fin 3 → Fin 5) := cubeWall (4*r+1) ∩ cube (Transport.center r k) r
  have hu (k) : U k ⊆ cubeWall (4*r+1) := Finset.inter_subset_left
  have hc (x : Site) (hx : x ∈ cubeWall (4*r+1)) : ∃ k, x ∈ U k := by
    obtain ⟨k,hk⟩ := Transport.exists_center hr (Finset.mem_sdiff.mp hx).1
    exact ⟨k, Finset.mem_inter.mpr ⟨hx,mem_cube.mpr hk⟩⟩
  have hk (k) : UniformCross D S (U k) C := by
    refine uniformCross_swap (uniformCross_exterior hr h (Transport.center r k) D (U k) S
      (fun _ hx => mem_cube.mp (Finset.mem_inter.mp hx).2) ?_)
    intro x hx hm
    apply hS x hx
    rw [Pressure.box_mem_iff] at hm ⊢
    intro i
    have hc' := (Pressure.box_mem_iff _ _).mp (Transport.center_mem r k) i
    specialize hm i
    rw [Pi.sub_apply] at hm
    omega
  simpa [Fintype.card_fun] using uniformCross_cover U hu hc hk

theorem uniformCross_outer_of_boundedTwist (h : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      UniformCross (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) C := by
  obtain ⟨C,hC,hbound⟩ := uniformCross_inner_of_boundedTwist h
  refine ⟨125*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2] with r hr
  intro m _
  exact uniformCross_annulus (by omega) (hbound r hr) _ _ fun _ hx => (Finset.mem_sdiff.mp hx).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
