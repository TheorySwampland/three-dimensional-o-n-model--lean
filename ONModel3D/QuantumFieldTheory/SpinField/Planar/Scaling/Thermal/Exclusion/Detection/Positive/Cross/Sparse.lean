module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Support

/-! Representatives at the given dyadic distance, including every
competitor in a countable charge family. Each has its own eventual
lattice threshold at that same distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology
open Wall (Pair Observable)
open Axial (far shifted)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}

def trivialPair : Pair :=
  ⟨∅,neighborhood ∅,Finset.Subset.refl _,1,1,
    fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => zero_le_one,fun _ => zero_le_one⟩

def room (N : ι → ℕ) (m : ℕ) (z : ℕ × ι) : Prop :=
  1 ≤ size (Axial.width z.1) (N z.2) ∧
    radius (Axial.width z.1) (N z.2) + (radius (Axial.width z.1) (N z.2) + 1) < 2 * (2^m*N z.2)

private theorem space (hn : Tendsto N l atTop) (m : ℕ) :
    ∀ᶠ z : ℕ × ι in atTop.curry l, room N m z := by
  have hy : (2:ℝ)*(1/2) < far m := by
    unfold far
    rw [show (2:ℝ)*(1/2) = 1 by norm_num]
    exact one_lt_pow₀ (by norm_num) (by omega)
  filter_upwards [geometry hn (by norm_num : (0:ℝ) < 1/2) hy] with z hz
  obtain ⟨hh,hl,hu⟩ := hz
  exact ⟨hh,by omega⟩

def sparse (d : ℝ) (K : Family N Axial.width) (m : ℕ) (z : ℕ × ι) : Pair :=
  if h : room N m z then by
    let r := radius (Axial.width z.1) (N z.2)
    let X : Observable := Axial.width z.1 ^ (-d) • sample K z.1 z.2
    let Y : Observable := far m ^ (2*d) • shifted N K d (far m) z.1 z.2
    refine ⟨box r,box (r+1),Critical.Activation.neighborhood_box r,X,Y,
      inside (K := K) (d := d) h.1 le_rfl (fun _ => rfl),
      outside (K := K) (d := d) (m := m) h.1 h.2 (fun _ => rfl),?_,?_⟩
    · exact fun σ => mul_nonneg (Real.rpow_pos_of_pos (Axial.width_pos _) _).le
        (read_nonneg _ _ σ)
    · intro σ
      change 0 ≤ far m ^ (2*d) * shifted N K d (far m) z.1 z.2 σ
      rw [Axial.shifted_eq]
      exact mul_nonneg (Real.rpow_pos_of_pos (show 0 < far m by unfold far; positivity) _).le
        (mul_nonneg (Real.rpow_pos_of_pos (Axial.width_pos _) _).le (read_nonneg ..))
  else trivialPair

theorem sparse_readout (hn : Tendsto N l atTop) (d : ℝ) (K : Family N Axial.width) (m : ℕ) :
    Readout l N d K m (sparse d K m) := by
  filter_upwards [space hn m] with z hz
  simp only [sparse,dite_eq_left hz]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
