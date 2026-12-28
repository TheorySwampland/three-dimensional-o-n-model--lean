module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Average
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform position estimates suffice for arbitrary signed template
integrals of ordinary magnetic words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open PowerSeries Asymptotics Real

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {F : ι → Slot}
    {H c K : ℝ} {D : ℕ} {A : ι → Average}

/-- Pull back the filter to all positions in the template. -/
abbrev Sample (A : ι → Average) := Σ s, (A s).Ω

def sample (A : ι → Average) (x : Sample A) : Slot := (A x.1).word x.2

theorem integral_growth (hc : ∀ᶠ s in l, (A s).Bounded K ∧ (A s).slot K = F s)
    (hg : Growth (comap Sigma.fst l) (fun x => a x.1) (sample A)) :
    Growth l a F := by
  constructor
  · filter_upwards [hc, eventually_comap.mp hg.zero] with s hs he
    rw [← hs.2]
    exact hs.1.zero fun x => he ⟨s,x⟩ rfl
  intro i
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [hc, eventually_comap.mp ((hg.positive i).bound hε)] with s hs he
  rw [← hs.2, Real.norm_of_nonneg (by positivity)]
  refine le_trans (hs.1.coefficient (by positivity) hε.le fun x => ?_)
    (mul_le_mul_of_nonneg_left (le_abs_self _) hε.le)
  have ht := he ⟨s,x⟩ rfl
  have hn : 0 ≤ (sample A ⟨s,x⟩).cost := zero_le_one.trans (hs.1.one x)
  rwa [Real.norm_of_nonneg hn, Real.norm_of_nonneg (by positivity)] at ht

/-- The signed integral is paid for by one power of the scale on the
moving side and one window unit on the stationary side. -/
theorem integral_transfer (ha : PositiveScale l a)
    (hc : ∀ᶠ s in l, (A s).Bounded K ∧ (A s).slot K = F s)
    (hg : Growth (comap Sigma.fst l) (fun x => a x.1) (sample A))
    (ht : Transfer (comap Sigma.fst l) (fun x => a x.1) (sample A) H c D) :
    Transfer l a F (H+1) c D := by
  refine ⟨⟨(integral_growth hc hg).bounded, ?_⟩, ?_⟩
  · intro R
    have hu := ha.zero.mul_const K
    rw [zero_mul] at hu
    filter_upwards [ht.control.accuracy (R+1)] with m hm
    filter_upwards [ha.pos, hu.eventually_le_const zero_lt_one, hc, eventually_comap.mp hm]
      with s hs he hb h₀
    rw [← hb.2]
    apply (hb.1.compare (pow_nonneg hs.le (R+1)) fun x => h₀ ⟨s,x⟩ rfl).trans
    rw [pow_succ, mul_assoc]
    exact mul_le_of_le_one_right (pow_nonneg hs.le _) he
  filter_upwards [hc, eventually_comap.mp ht.stationary,
    ha.window_top.eventually_ge_atTop K] with s hb h₀ he
  rw [← hb.2]
  have hu := hb.1.restore (Real.exp_pos (H * window a s - c * depth a D s)).le
    (fun x => h₀ ⟨s,x⟩ rfl)
  have hv : K ≤ exp (window a s) :=
    he.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine ⟨hu.1, hu.2.trans ((mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans_eq ?_)⟩
  rw [← Real.exp_add]
  exact congrArg Real.exp (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
