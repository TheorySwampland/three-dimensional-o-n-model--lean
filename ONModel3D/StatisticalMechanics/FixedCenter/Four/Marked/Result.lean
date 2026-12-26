module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Pendant
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Charge
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Relative
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Minor
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked.Limit
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Conditional
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Sphere

/-! The actual-field comparisons on an easy graph and with any fixed
outer record. Both allow previously imposed exterior Gaussian penalties. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked

open LeeYang Moderate.Compare Column
open Large.Plane (energy)
open LayerBridge.Capacity (mean_le)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g : I → ℝ} {U : (I → Spin N) → ℝ}

theorem basic (h : Easy hab J g U) (u v : E → I) :
    let L := mean (energy a u v J g U)
    Basic (mag L a) (fun i => same L a b i i) (same L a b) (Sign.triple L a b)
      (Matrix.of (pair L b)) g := by
  intro L
  have hc := h.continuous_energy u v
  exact {
    x_nonneg := first_nonneg h u v
    x_le := fun i => mean_le hc (continuous_coord i a) fun σ =>
      (le_abs_self _).trans (abs_coordinate_le (σ i) a)
    A_lower := fun i => by
      simpa only [L, mag, same, sq] using first_pow_four_le h u v i
    A_upper := same_upper h u v
    B_nonneg := split_mean_nonneg h u v
    B_symm := same_symm L a b
    B_diag := fun _ => rfl
    B_lower := same_lower h u v
    B_minor := same_minor h u v
    H_nonneg := triple_nonneg h u v
    H_upper := triple_upper h u v
    H_le := triple_le h u v
    H_sum := triple_sum h u v
    K_nonneg := empty_nonneg h u v
    K_le := fun i j => mean_le hc ((continuous_coord i b).mul (continuous_coord j b)) fun σ =>
      (le_abs_self _).trans (by
        change |(σ i).val b * (σ j).val b| ≤ 1
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_coordinate_le (σ i) b)).trans
          (abs_coordinate_le (σ j) b))
    K_symm := fun i j => congrArg L (funext fun σ => mul_comm ((σ i).val b) ((σ j).val b))
    K_sum := ward h u v
  }

theorem look_basic [DecidableEq I] (h : Easy hab J g U) (u v : E → I)
    (S : Finset I) (σ : I → Spin N) :
    let L := Column.read hab (energy a u v J g U) S σ
    Basic (mag L a) (fun i => same L a b i i) (same L a b) (Sign.triple L a b)
      (Matrix.of (pair L b)) g := by
  obtain ⟨V,hV,ht⟩ := h.exists_limit u v S σ
  have hb (i j : I) := ht _ (((continuous_coord i a).mul (continuous_coord j a)).sub
    ((continuous_coord i b).mul (continuous_coord j b)))
  exact Basic.limit (fun n => basic (hV n) u v)
    (fun i => ht _ (continuous_coord i a)) (fun i => hb i i) hb
    (fun i j => ht _ (((continuous_coord i a).mul (continuous_coord i b)).mul
      (continuous_coord j b)))
    (fun i j => ht _ ((continuous_coord i b).mul (continuous_coord j b)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Marked
end
