module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Slow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The measured coefficient is a sum over future readings and their
causal histories. Exponential decay on the two indices absorbs a small
discount on the time of each coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor

open Filter Finset Real
open scoped Topology

variable {E X σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter σ} {K : σ → ℕ} {γ c C B : ℝ}
    {J : σ → ℕ → ℕ → E →L[ℝ] X} {H : ℕ → ℕ → E →L[ℝ] X}

/-- Row `j` measures the potential seen after predicting the detector
through `j` steps. Column `k` reads the delayed low coefficient. -/
def response (n : ℕ) (H : ℕ → ℕ → E →L[ℝ] X) (b : ℤ → E) : X :=
  ∑ j ∈ range n, ∑ k ∈ range (j+n), H j k (b ((j:ℤ)-1-k))

def law (H : ℕ → ℕ → E →L[ℝ] X) (v : E) : X :=
  ∑' j, ∑' k, H j k v

structure Kernel (l : Filter σ) (K : σ → ℕ) (J : σ → ℕ → ℕ → E →L[ℝ] X)
    (H : ℕ → ℕ → E →L[ℝ] X) (c C : ℝ) : Prop where
  growing : Tendsto K l atTop
  pos : 0 ≤ C
  limit : ∀ j k, Tendsto (fun s => J s j k) l (𝓝 (H j k))
  bound : ∀ᶠ s in l, ∀ j < K s, ∀ k < j + K s,
    ‖J s j k‖ ≤ C * exp (-(c*j)) * exp (-(c*k))

theorem Kernel.mono (h : Kernel l K J H c C) {g : Filter σ} (hg : g ≤ l) :
    Kernel g K J H c C :=
  ⟨h.growing.mono_left hg,h.pos,fun j k => (h.limit j k).mono_left hg,h.bound.filter_mono hg⟩

theorem scale (n : ℕ) (H : ℕ → ℕ → E →L[ℝ] X) (b : ℤ → E) (r : ℝ) :
    response n H (fun j => r • b j) = r • response n H b := by
  simp only [response,map_smul,smul_sum]

theorem add (n : ℕ) (H : ℕ → ℕ → E →L[ℝ] X) (a b : ℤ → E) :
    response n H (fun j => a j + b j) = response n H a + response n H b := by
  simp only [response,map_add,sum_add_distrib]

theorem entry (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {j k : ℕ} {L : E →L[ℝ] X} {v : E}
    (hL : ‖L‖ ≤ C * exp (-(c*j)) * exp (-(c*k)))
    (hv : ‖v‖ ≤ B * exp (γ*((j:ℤ)-1-k).natAbs)) :
    ‖L v‖ ≤ C * B * exp γ * exp (-(c-γ))^j * exp (-(c-γ))^k := by
  have hj : (((j:ℤ)-1-k).natAbs:ℝ) ≤ j+1+k := by
    exact_mod_cast (show ((j:ℤ)-1-k).natAbs ≤ j+1+k by omega)
  refine (L.le_opNorm v).trans ((mul_le_mul hL hv (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_assoc C,mul_mul_mul_comm C,mul_assoc (C*B),mul_assoc (C*B)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hB)
  rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add,
    ← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hj hγ])

theorem ratio (hc : γ < c) : exp (-(c-γ)) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sub_pos.mpr hc))

def cost (C c γ : ℝ) := C * exp γ * (1-exp (-(c-γ)))⁻¹ * (1-exp (-(c-γ)))⁻¹

theorem cost_nonneg (hC : 0 ≤ C) (hc : γ < c) : 0 ≤ cost C c γ := by
  have := sub_pos.mpr (ratio hc)
  unfold cost
  positivity

theorem partial_bound {Y : Type*} [NormedAddCommGroup Y] {f : ℕ → Y}
    {D : ℝ} (hD : 0 ≤ D) (hc : γ < c) (n : ℕ)
    (h : ∀ k < n, ‖f k‖ ≤ D * exp (-(c-γ))^k) :
    ‖∑ k ∈ range n, f k‖ ≤ D * (1-exp (-(c-γ)))⁻¹ := by
  have hs := summable_geometric_of_lt_one (Real.exp_pos _).le (ratio hc)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk => h k (mem_range.mp hk)).trans ?_)
  rw [← mul_sum,← tsum_geometric_of_lt_one (Real.exp_pos _).le (ratio hc)]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => by positivity) hD

theorem bounded {n : ℕ} {b : ℤ → E} (hγ : 0 ≤ γ) (hc : γ < c)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (h : ∀ j < n, ∀ k < j+n,
      ‖H j k‖ ≤ C * exp (-(c*j)) * exp (-(c*k)))
    (hb : ∀ i : ℤ, i.natAbs ≤ n → ‖b i‖ ≤ B * exp (γ*i.natAbs)) :
    ‖response n H b‖ ≤ cost C c γ * B := by
  have hr := sub_pos.mpr (ratio hc)
  rw [response,cost,mul_right_comm _ _ B]
  have he : C * exp γ * (1-exp (-(c-γ)))⁻¹ * B =
      C * B * exp γ * (1-exp (-(c-γ)))⁻¹ := by ring
  rw [he]
  refine partial_bound (by positivity) hc n fun j hj => ?_
  rw [mul_right_comm _ _ (exp (-(c-γ))^j)]
  refine partial_bound (by positivity) hc (j+n) fun k hk => ?_
  exact entry hγ hC hB (h j hj k hk) (hb _ (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor
end
