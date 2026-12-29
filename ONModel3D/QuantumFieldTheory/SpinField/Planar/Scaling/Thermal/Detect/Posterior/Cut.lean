module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Bound

/-!
# Cutting a small number of translated cubes in a finite free volume
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Posterior
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}

open StatisticalMechanics (volumeLaw)
open WallGate (Family)

variable {b R : ℕ} {x y : Site}

theorem Costs.multiple [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    {x : Fin n → Site} (hx : ∀ i, x i ∈ box R) (hd : Apart x r)
    {f : Fin n → Observable} (hf : ∀ i, Local r (f i)) :
    (∫ ω, ∏ i, |shift (x i) (f i) ω| ∂(freeCube β R).toMeasure) ≤
      C ^ n * ∏ i, ∫ ω, |f i ω| ∂(freeCube β r).toMeasure := by
  let D (i) := move (x i) (box (4*r))
  let S (i) := move (x i) (box r)
  let T (i) := move (x i) (cubeWall (4*r))
  have hr' := h.lower.trans hr
  have hF : Family (box (4*R)) D S T :=
    ⟨fun i => inside (hx i) hR, WallGate.apart_disjoint hd,
      fun _ => Finset.map_subset_map.mpr (Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (WallGate.cube_disjoint (by omega)),
      fun _ => Finset.inter_subset_left.trans (WallGate.moved_inside _ (by omega))⟩
  have hy (i) : IsBoundedObservable (shift (x i) (f i)) := (hf i).bounded.translate _
  have hl (i) : DependsOn (shift (x i) (f i)) (S i : Set Site) := shift_dependsOn (hf i).depends _
  have hu := hF.bounded_estimate (coupling_pos β).le ⟨0, origin_mem _⟩
    (C := fun _ => C) (fun _ => h.pos) (fun i => WallGate.Cost.move_by (h.inner r hr) (x i)) hy hl
  have he (i) : (∫ ω, |shift (x i) (f i) ω| ∂(volumeLaw β (D i) 0 (exterior 0)).toMeasure)
      = ∫ ω, |f i ω| ∂(freeCube β r).toMeasure :=
    Detect.shifted_integral (F := fun ω => |f i ω|) (hf i).bounded.1.abs (x i) _
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hu
  exact hu

theorem Costs.one [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    (hx : x ∈ box R) (hX : Local r X) :
    (∫ ω, |shift x X ω| ∂(freeCube β R).toMeasure) ≤
      C * ∫ ω, |X ω| ∂(freeCube β r).toMeasure := by
  have hu := h.multiple (n := 1) hr hR (x := fun _ => x) (fun _ => hx)
    (fun _ _ hij => (hij (Subsingleton.elim _ _)).elim) (f := fun _ => X) (fun _ => hX)
  simpa only [Fin.prod_univ_one, pow_one] using hu

theorem Costs.two [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hR : 2*r ≤ R)
    (hx : x ∈ box R) (hy : y ∈ box R) (hd : 16*(r:ℝ) < dist x y)
    (hX : Local r X) (hY : Local r Y) :
    (∫ ω, |shift x X ω| * |shift y Y ω| ∂(freeCube β R).toMeasure) ≤
      C^2 * ((∫ ω, |X ω| ∂(freeCube β r).toMeasure) * ∫ ω, |Y ω| ∂(freeCube β r).toMeasure) := by
  have ha : Apart ![x,y] r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dist_comm y x]
  have h₁ : ∀ i : Fin 2, ![x,y] i ∈ box R := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h₂ : ∀ i : Fin 2, Local r (![X,Y] i) := by
    intro i
    fin_cases i
    · exact hX
    · exact hY
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h.multiple hr hR h₁ ha h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior
end
