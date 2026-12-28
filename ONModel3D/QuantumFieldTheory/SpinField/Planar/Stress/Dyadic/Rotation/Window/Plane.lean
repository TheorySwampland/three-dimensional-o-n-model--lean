module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube

/-! # One plane rotation with an arbitrary initial orientation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Critical.Interaction hiding radius
open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Grid (Law turn)
open scoped Topology

open Real
variable {ν : Law} {R p C N : ℝ} {m n : ℕ} {g : SpinGroup 3} {t : Fin 3}

def smeared (ν : Law) (R N : ℝ) (l : Fin n → Fin 2) (w : Config 2 n → ℝ)
    (g : SpinGroup 3) : ℝ :=
  ∫ x in region n (exp N), w x * pointMoment ν R l (turn g ∘ x)

theorem PairBound.uniform (h : PairBound ν R p C) (hν : IsFreeBoundaryState betaChi ν)
    (hR : 0 ≤ R) (hC : 0 < C) (hp : 0 < p) (hu : p < 3/4) (hN : Large p C N)
    (hn : (n:ℝ) ≤ 2*N) (l : Fin n → Fin 2) (g : SpinGroup 3) :
    Square (volume.restrict (region n (exp N))) N
      (fun x => pointMoment ν R l (turn g ∘ x)) := by
  obtain ⟨hi, hb⟩ := h.square hν hR hC hp hu g l (cube_finite (exp N))
  refine ⟨?_, hi, hb.trans (hN.square_le hC hp hu hn)⟩
  exact (measurable_pointMoment ν R l).comp (Measurable.of_eval fun i =>
    (Root.Frame.turn_preserving g).measurable.comp (measurable_pi_apply i))

/-- Apply the pointwise comparison only on the complement of two sets
of near collisions. The initial frame can already be rotated. -/
theorem PointBound.smeared_le (hq : PointBound ν R N m g t) (h : PairBound ν R p C)
    (hν : IsFreeBoundaryState betaChi ν) (hR : 0 ≤ R) (hC : 0 < C)
    (hp : 0 < p) (hu : p < 3/4) (hN : Large p C N) (hn : (n:ℝ) ≤ 2*N)
    (hn' : n < m) (l : Fin n → Fin 2) (w : Config 2 n → ℝ)
    (hw : Measurable w) (hb : ∀ x, |w x| ≤ budget N) (u : SpinGroup 3) :
    |smeared ν R N l w (g*u) - smeared ν R N l w u| ≤ exp (-(N^6)/4) := by
  let ρ := (volume : Measure (Config 2 n)).restrict (region n (exp N))
  let r := exp (-(N^6))
  have hr : 0 ≤ r := (exp_pos _).le
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr (region_finite n _)
  have hi : ρ.real Set.univ ≤ budget N := by
    rw [show ρ.real Set.univ = volume.real (region n (exp N)) from measureReal_restrict_apply_univ _]
    exact hN.region_le hn
  have hs (g : SpinGroup 3) := h.uniform hν hR hC hp hu hN hn l g
  refine (hs (g*u)).compare (hs u) hN hi hw hb
    ((close_measurable n t u r).union (close_measurable n t (g*u) r)) ?_ ?_
  · have hD : 1 ≤ exp N := by linarith [hN.exp_large]
    refine (measureReal_union_le _ _).trans ((add_le_add
      (close_mass n hD hr t u) (close_mass n hD hr t (g*u))).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hN.union_le hn) hr)
    ring
  · intro x hx
    rw [Set.mem_union, not_or] at hx
    exact hq _ hn' l (turn u ∘ x) (not_not.mp hx.1) (not_not.mp hx.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
