module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Later

/-! Read a single physical label at two lattice planes. The reading
may be chosen separately for each tolerance. Its lower support ensures
that the two estimates use a common Gibbs evolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber level band level_le_band band_mono)
open Detection.Mixing (Advances RegularHeat multiplier)
open Detection.Positive.Cross (Frame transition_stable)
open Detection.Positive.Cross.Ratio (dense)
open ContinuousLinearMap (adjoint)

variable {ι : Type*} {l : Filter ι} {N p q : ι → ℕ} {P : Fiber}
    [CompleteSpace P.E] {C : Frame P l} {t : ℝ} {x y : P.E} {S : Motion P}
open Detection.Mixing (borel borel_pow transition transition_bound Doubling)
open Stress.Fixed.Construction.Displacement (coord_le)

/-- A common lattice source for the two readings of a single energy mode. -/
def Pair (C : Frame P l) (p : ι → ℕ) (x y : P.E) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ i in l, ∃ X : Observable,
    IsBoundedObservable X ∧ DependsOn X (box (p i) : Set Site) ∧
    dist (borel (p i) X) (C.lift i x) +
      dist (borel (p i+p i) X) (C.lift i y) < ε

omit [CompleteSpace P.E] in
theorem Pair.advance (h : Pair C p x y) : Advances C C p x y := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h ε he] with i hi
  obtain ⟨X,hX,hx,hd⟩ := hi
  have hl : DependsOn X (Stiffness.Markov.lower 2 (p i:ℤ)) :=
    hx.mono fun _ hy => (coord_le hy 2).2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  rw [borel_pow hX hl,dist_comm (borel (p i) X)] at hd
  exact lt_of_le_of_lt ((dist_triangle _ _ _).trans
    (add_le_add (Detection.Positive.heat_le transition_bound _ _ _) le_rfl)) hd

omit [CompleteSpace P.E] in
theorem change_time (h : Advances C C p x y) (hn : Tendsto N l atTop) (ht : 0 < t)
    (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t))
    (hq : Tendsto (fun i => (q i:ℝ)/N i) l (𝓝 t)) : Advances C C q x y := by
  have hb := (C.norm x).eventually_le_const (lt_add_one ‖x‖)
  have ha := (transition_stable hn ht hq hp hb).add h
  rw [add_zero] at ha
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) ha

def Plates (C : Frame P l) (S : Motion P) (N : ι → ℕ) : Prop :=
  ∀ t > (0:ℝ), ∀ e, ∀ x ∈ level P.heat e,
    Pair C (fun i => ⌊t*N i⌋₊) (S.terminal t x) (S.terminal (2*t) (multiplier 1 e • x))

theorem Plates.double (h : Plates C S N) (hn : Tendsto N l atTop) :
    Doubling C N S.terminal :=
  fun _ ht _ hp e x hx => change_time (h _ ht e x hx).advance hn ht (radius_limit hn ht) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
