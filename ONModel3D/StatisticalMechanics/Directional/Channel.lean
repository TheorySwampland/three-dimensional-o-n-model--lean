module

public import ONModel3D.StatisticalMechanics.Directional.Estimate
public import ONModel3D.StatisticalMechanics.Directional.Leak

/-! Uniform finite-channel estimates for fixed spins, including the
conditional exceptional probability in ising-ii/random.md (6).
The finite alphabet does not contain the auxiliary error bit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β)

abbrev Letter := M.C.Letter

abbrev good (z : M.Letter) := M.C.good z

def prob (x : Spin N) (z : M.Letter) := M.C.report M.ε x z

def bond (z w : M.Letter) := M.C.bond β M.ε z w

def cost (z w : M.Letter) := M.C.width β z w

def rate := M.C.bound β M.ε

def alpha := M.C.alpha β M.ε

theorem nonempty : Nonempty M.Letter := by
  obtain ⟨i⟩ := M.C.nonempty.coe_sort
  exact ⟨.inr (fun _ => false), i⟩

theorem prob_pos (x : Spin N) (z : M.Letter) : 0 < M.prob x z :=
  M.C.report_pos M.noise_pos M.noise_lt x z

theorem prob_lower (z : M.Letter) : ∃ d : ℝ, 0 < d ∧ ∀ x, d ≤ M.prob x z :=
  ⟨_, mul_pos (freq_pos z.1) (div_pos M.noise_pos M.C.card_pos),
    fun x => M.C.report_lower M.noise_lt.le x z⟩

theorem prob_sum (x : Spin N) : ∑ z, M.prob x z = 1 := M.C.sum_report M.ε x

theorem continuous_prob (z : M.Letter) : Continuous (fun x => M.prob x z) :=
  M.C.report_continuous M.ε z

theorem good_measurable (z : M.Letter) : MeasurableSet (M.good z) :=
  (M.C.open_good z).measurableSet

theorem alpha_pos : 0 < M.alpha := M.C.alpha_pos β M.noise_pos M.noise_lt

theorem alpha_lt : M.alpha < 1 := M.leak_lt

theorem rate_nonneg (hb : 0 ≤ β) : 0 ≤ M.rate := M.C.bound_nonneg hb M.ε

theorem rate_lt : 5*M.rate < 1 := M.contraction

theorem bond_nonneg (hb : 0 ≤ β) (z w : M.Letter) : 0 ≤ M.bond z w :=
  M.C.bond_nonneg hb M.ε z w

theorem cost_nonneg (hb : 0 ≤ β) (z w : M.Letter) : 0 ≤ M.cost z w :=
  M.C.width_nonneg hb z w

theorem bond_symm (z w : M.Letter) : M.bond z w = M.bond w z := M.C.bond_symm β M.ε z w

theorem bond_eq (z w : M.Letter) :
    M.bond z w = Real.tanh (M.cost z w) + 3 * Real.sqrt M.alpha := rfl

theorem mean_bond_le (hb : 0 ≤ β) (x y : Spin N) :
    (∑ z, M.prob x z * ∑ w, M.prob y w * (M.bond z w)^2) ≤ M.rate^2 :=
  M.C.mean_bond_le hb M.noise_pos M.noise_lt x y

theorem interaction_le (hb : 0 ≤ β) {z w : M.Letter} {x x' y y' : Spin N}
    (hx : x ∈ M.good z) (hx' : x' ∈ M.good z) (hy : y ∈ M.good w) (hy' : y' ∈ M.good w) :
    |β * ⟪x.val-x'.val,y.val-y'.val⟫_ℝ| ≤ 4 * M.cost z w :=
  M.C.interaction_le hb M.width_pos M.width_le hx hx' hy hy'

theorem leak (z : M.Letter) (w : Spin N → ℝ) (hw : Continuous w)
    (hl : ∀ s, Real.exp (-(6*β)) ≤ w s) (hu : ∀ s, w s ≤ Real.exp (6*β)) :
    (∫ s in (M.good z)ᶜ, w s * M.prob s z ∂sphereLaw N) ≤
      M.alpha * (∫ s, w s * M.prob s z ∂sphereLaw N) := by
  have hg : (M.good z)ᶜ = {s | M.C.q (dir z.1) z.2 s = 0} := by
    ext s
    change ¬0 < M.C.q (dir z.1) z.2 s ↔ M.C.q (dir z.1) z.2 s = 0
    exact ⟨fun h => le_antisymm (not_lt.mp h) (M.C.nonneg _ _ _), fun h => h ▸ lt_irrefl _⟩
  have h := M.C.leak z.1 z.2 M.noise_pos M.noise_lt w hw hl hu
  rw [hg]
  simp only [prob,Cover.report, mul_left_comm (w _) (freq z.1),integral_const_mul]
  rw [mul_left_comm M.alpha]
  exact mul_le_mul_of_nonneg_left h (freq_pos _).le

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
