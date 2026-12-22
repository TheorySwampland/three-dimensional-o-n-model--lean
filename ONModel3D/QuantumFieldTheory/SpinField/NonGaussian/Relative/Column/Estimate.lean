module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Column.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Column.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Prices

/-! Column sums with an ordinary endpoint at distance at least
a fixed fraction of the cell width. The density is evaluated at
the actual distance to that endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Encounter NearLeg Threshold
open Charge.Tail (radius radius_sub radius_le)
open Dipole.Label (Far)

open Weak
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ Z : ℝ} {i k : ℕ}
  {x t o z : Site} {J : State}

theorem block_dist (hx : x ∈ block o i) (hz : z ∈ block o i) :
    dist z x < (2:ℝ)^i := by
  obtain ⟨a,ha⟩ := QFTInfra.LatticeMaximalCorrelation.exists_dist_eq_coord z x
  rw [ha,abs_lt]
  have hi := mem_cube.mp hx a
  have hj := mem_cube.mp hz a
  exact_mod_cast (show -((2^i:ℕ):ℤ) < z a - x a ∧ z a - x a < ((2^i:ℕ):ℤ) by omega)

theorem visit_same (J : State) (x t : Site) : J.visit x t x = J.pair x t := by
  simp only [State.visit,State.pair,sq,mul_div_mul_right_eq_div]

def Column (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (k : ℕ) (Z : ℝ) : Prop :=
  ∀ {o i x t} {J : State}, x ∈ block o i → (2:ℝ)^(i-k) ≤ dist t x →
    J.pair x t ≤ twoPoint ν (x-t) →
    (∀ z ∈ block o i, J.visit x t z ≤ Bridge.fourPoint ν x x t z) →
    let U := boxDensity ν (radius (t-x))
    J.pair x t ≤ Z * U ∧
    ∑ z ∈ block o i, J.visit x t z ≤ Z * U * duration ν ρ i

theorem column (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (k : ℕ) :
    ∃ Z : ℝ, 0 < Z ∧ Column ν ρ k Z := by
  obtain ⟨C,hC,h⟩ := control hν hρ hρ'
  have hp := factor_pos
  have hd := duration_pos hν ρ 0
  obtain ⟨K,hK,hb,hg⟩ := exists_shell hρ' (C * ((2:ℝ)^k)^ρ)
    (max factor (factor/duration ν ρ 0))
  refine ⟨K,hK,?_⟩
  intro o i x t J hx ht hj hv U
  have hs : 0 < dist t x := lt_of_lt_of_le (by positivity) ht
  have hr : 0 < radius (t-x) := by
    exact Nat.cast_pos (α := ℝ) |>.mp (by rwa [radius_sub])
  have hu : 0 < U := boxDensity_pos hν hr
  have ht' : J.pair x t ≤ factor * U := by
    rw [← neg_sub,Threshold.twoPoint_neg hν] at hj
    exact hj.trans (point_near hν hr (by rw [cast_radius]; linarith only [norm_nonneg (t-x)]))
  refine ⟨ht'.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hb) hu.le),
    shell_sum (x := x) hν (by positivity) hK.le hu.le hg ?_ ?_ (fun _ hz => block_dist hx hz)⟩
  · rw [visit_same]
    have he := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hb)
    exact ht'.trans ((mul_le_mul_of_nonneg_right he hu.le).trans_eq (by ring))
  intro j hj' z hz hdist
  have hh := hv z hz
  rw [Bridge.fourPoint_comm_right,Mirror.center hν] at hh
  have hl : (2:ℝ)^(j-k) ≤ ‖z-x‖ := by
    rw [← dist_eq_norm]
    exact (pow_le_pow_right₀ (by norm_num) (Nat.sub_le j k)).trans hdist
  have hw : (2:ℝ)^(j-k) ≤ ‖t-x‖ := by
    rw [← dist_eq_norm]
    exact (pow_le_pow_right₀ (by norm_num) (by omega : j-k ≤ i-k)).trans ht
  exact (hh.trans (h (j-k) _ _ hl hw)).trans
    ((mul_le_mul_of_nonneg_left (width_shift hν hρ j k)
      (mul_nonneg (zero_le_one.trans hC) hu.le)).trans_eq (by unfold U; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
