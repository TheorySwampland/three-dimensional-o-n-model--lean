module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Local

/-!
# Unit coefficient arrays of parallel angular currents
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}


def array (r : ℕ) (i : Fin 3) (a : Site → ℝ) : Observable :=
  ∑ x ∈ box r, a x • push x (atom i)

theorem array_local (hr : 0 < r) (i : Fin 3) (a : Site → ℝ) :
    Posterior.Local (3*r) (array r i a) :=
  Posterior.Local.sum fun _ hx => (((atom_local i).translate hx).smul _).mono (by omega)

theorem array_apply (r : ℕ) (i : Fin 3) (a : Site → ℝ) (σ : SpinConfiguration 2) :
    array r i a σ = ∑ x ∈ box r, a x * Current.bond betaChi i x σ := by
  simp only [array, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (a x * ·) (congrFun (atom_shift i x) σ)

def scaled (r : ℕ) (i : Fin 3) (x : Site) : ℝ := (r:ℝ) / 6 * coeff r i x

theorem scaled_le (hr : 0 < r) (i : Fin 3) (x : Site) : |scaled r i x| ≤ 1 := by
  rw [scaled, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r:ℝ) / 6)]
  exact (mul_le_mul_of_nonneg_left (coeff_bound hr i x)
    (by positivity : 0 ≤ (r:ℝ) / 6)).trans_eq (by field_simp)

theorem J_array (hr : 0 < r) (i : Fin 3) :
    J r i = (6 / (r:ℝ)) • array (2*r) i (scaled r i) := by
  funext σ
  rw [J, Pi.smul_apply, smul_eq_mul, array_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by unfold scaled; field_simp

def cellWeight (r : ℕ) (a : Site → ℝ) (x y : Site) : ℝ :=
  if x + y ∈ box r then a (x+y) else 0

theorem cellWeight_le (ha : ∀ x, |a x| ≤ 1) (r : ℕ) (x y : Site) :
    |cellWeight r a x y| ≤ 1 := by
  unfold cellWeight
  split
  · exact ha _
  · simp

theorem array_refine (hs : s ≤ r) (i : Fin 3) (a : Site → ℝ) :
    (↑(box s).card : ℝ) • array r i a =
      ∑ x ∈ box (2*r), push x (array s i (cellWeight r a x)) := by
  funext σ
  have he (x y : Site) : Current.bond betaChi i y
      (QFTInfra.LatticeMaximalCorrelation.translate x σ) = Current.bond betaChi i (x+y) σ := by
    simp [Current.bond, StatisticalMechanics.Stiffness.current, QFTInfra.LatticeMaximalCorrelation.translate, add_assoc]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, push, Function.comp_apply, array_apply,
    he, cellWeight, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := box (2*r)), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x _ => x + y) (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
  intro z hz
  have hn : -y ∈ box s := mem_box_norm.mpr ((norm_neg _).trans_le (mem_box_norm.mp hy))
  have h : z - y ∈ box (2*r) :=
    Cut.box_subset (by omega : r+s ≤ 2*r) (by simpa only [sub_eq_add_neg] using add_mem hz hn)
  exact ⟨z-y, Finset.mem_filter.mpr ⟨h, by simpa using hz⟩, sub_add_cancel _ _⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
