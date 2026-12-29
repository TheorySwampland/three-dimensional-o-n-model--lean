module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Comparison of the cube of double radius with the full row and with
separated copies in a larger cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter
open StatisticalMechanics (move mem_move volumeLaw isFreeBoundaryState_iff_tendsto)
open StatisticalMechanics.PhaseDiagram
open WallGate (Cost Family)
open scoped Topology

/-- Cost on the cube with side radius 8r, matching the sixth moment
in the definition of `OddGain`. -/
def Price (β : ℝ) (r : ℕ) (C : ℝ) : Prop :=
  Cost β (box (4 * (2*r))) (box (2*r)) (cubeWall (4 * (2*r))) C

theorem price_of_twist (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, Coupling β → ∀ r : ℕ, 0 < r → Price β r C := by
  obtain ⟨C,hC,h⟩ := WallGate.heatedPinning ht
  exact ⟨C,hC,fun β _ r hr =>
    (h β (coupling_pos β).le (coupling_le β) (2*r) (by omega)).1⟩

variable {C : ℝ} {A n : ℕ}

/-- Cost comparison from the infinite state to the smaller free box. -/
theorem state_le (hν : Row β ν)
    (hC : 0 < C) (hc : Price β r C) (hr : 0 < r)
    (hX : IsBoundedObservable X) (hdep : DependsOn X (box r : Set Site)) :
    (∫ σ, |X σ| ∂ν.toMeasure) ≤ C * ∫ σ, |X σ| ∂(freeCube β (2*r)).toMeasure := by
  have hLim := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν.free
  have hS : ∀ᶠ m : ℕ in atTop, Family (box m)
      (fun _ : Unit => box (4 * (2*r))) (fun _ => box (2*r))
      (fun _ => cubeWall (4 * (2*r))) := by
    filter_upwards [eventually_ge_atTop (4 * (2*r))] with m hm
    exact ⟨fun _ => Critical.Cut.box_subset hm,
      fun _ _ hij => (hij (Subsingleton.elim _ _)).elim,
      fun _ => Critical.Cut.box_subset (by omega), fun _ => Finset.sdiff_subset,
      fun _ => WallGate.cube_disjoint (by omega), fun _ =>
        Finset.inter_subset_left.trans (WallGate.cube_inside (by omega))⟩
  have hh := WallGate.limit_estimate (coupling_pos β).le
    (fun m => ⟨0, origin_mem m⟩) (C := fun _ => C) (fun _ => hC) hLim
    (μ := fun _ => freeCube β (2*r)) (fun _ => tendsto_const_nhds) hS
    (Eventually.of_forall fun _ _ => Set.inter_subset_left)
    (Eventually.of_forall fun _ _ => hc) (F := fun _ => X) (fun _ => hX)
    (fun _ => dependsOn_box_mono (by omega) hdep)
  simpa only [Fintype.prod_unique] using hh

private theorem inside {u : Site} (hu : u ∈ box (A*r)) (hA : 2 ≤ A) :
    move u (box (4 * (2*r))) ⊆ box (4 * (2 * (A*r))) := by
  intro x hx
  have he : x - u ∈ box (4 * (2*r)) := (mem_move u _).mp (by simpa using hx)
  have har : 2*r ≤ A*r := Nat.mul_le_mul_right r hA
  simpa only [sub_add_cancel] using
    Critical.Cut.box_subset (show 4 * (2*r) + A*r ≤ 4 * (2 * (A*r)) by omega)
      (add_mem he hu)

theorem product_le [Coupling β] (hC : 0 < C) (hc : Price β r C) (hr : 0 < r) (hA : 2 ≤ A)
    {x : Fin n → Site} (hx : ∀ i, x i ∈ box (A*r)) (hd : Apart x (2*r))
    (hX : IsBoundedObservable X) (hdep : DependsOn X (box r : Set Site)) :
    (∫ σ, ∏ i, |shift (x i) X σ| ∂(freeCube β (2*(A*r))).toMeasure) ≤
      C ^ n * (∫ σ, |X σ| ∂(freeCube β (2*r)).toMeasure)^n := by
  let D (i) := move (x i) (box (4*(2*r)))
  let S (i) := move (x i) (box (2*r))
  let T (i) := move (x i) (cubeWall (4*(2*r)))
  have hF : Family (box (4 * (2*(A*r)))) D S T :=
    ⟨fun i => inside (hx i) hA, WallGate.apart_disjoint hd,
      fun _ => Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (WallGate.cube_disjoint (by omega)),
      fun _ => Finset.inter_subset_left.trans (WallGate.moved_inside _ (by omega))⟩
  have hy (i) : IsBoundedObservable (shift (x i) X) := hX.translate (x i)
  have hl (i) : DependsOn (shift (x i) X) (S i : Set Site) := fun _ _ he =>
    hdep fun u hu => he _ ((mem_move _ _).mpr (Critical.Cut.box_subset (by omega) hu))
  have h := hF.bounded_estimate (coupling_pos β).le ⟨0, origin_mem _⟩
    (C := fun _ => C) (fun _ => hC) (fun i => WallGate.Cost.move_by hc (x i)) hy hl
  have he (i) : (∫ σ, |shift (x i) X σ| ∂(volumeLaw β (D i) 0 (exterior 0)).toMeasure)
      = ∫ σ, |X σ| ∂(freeCube β (2*r)).toMeasure :=
    Detect.shifted_integral (F := fun σ => |X σ|) hX.1.abs (x i) _
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd
end
