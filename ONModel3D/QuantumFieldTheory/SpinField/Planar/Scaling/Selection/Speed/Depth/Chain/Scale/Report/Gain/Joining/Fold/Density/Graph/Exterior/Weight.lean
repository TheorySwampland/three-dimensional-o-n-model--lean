module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Channel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common exponential weight for the two orientations of the shell equations. Fixed shifts consume only the ratio at the long step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter
open scoped Topology

def weight (γ : ℝ) (n : ℤ) := γ^n.natAbs

def Rated {E : Type*} [NormedAddCommGroup E] (γ : ℝ) (Y : ℤ → E) (R : ℝ) : Prop :=
  ∀ n, weight γ n * ‖Y n‖ ≤ R

variable {γ b R C q : ℝ} {k : ℕ}

theorem weight_pos (hγ : 0 < γ) (n : ℤ) : 0 < weight γ n := pow_pos hγ _

theorem cost (hγ : 0 < γ) (hl : γ ≤ 1) (hk : b ≤ γ^k) (hb : 0 < b)
    (n m : ℤ) (j : ℕ) (hm : m.natAbs ≤ k*j) :
    weight γ n ≤ (b⁻¹)^j * weight γ (n+m) := by
  rw [inv_pow,inv_mul_eq_div,le_div_iff₀ (pow_pos hb _)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hk j)
    (weight_pos hγ _).le).trans ?_
  rw [weight,weight,← pow_mul,← pow_add]
  exact pow_le_pow_of_le_one hγ.le hl ((Int.natAbs_add_le n m).trans (Nat.add_le_add_left hm _))

variable {E : Type*} [NormedAddCommGroup E] {Y : ℤ → E}

theorem Rated.shift (hy : Rated γ Y R) (hγ : 0 < γ) (hl : γ ≤ 1) (hk : b ≤ γ^k)
    (hb : 0 < b) (n : ℤ) (j : ℕ) :
    weight γ n * ‖Y (n + ((k*j:ℕ):ℤ))‖ ≤ (b⁻¹)^j * R := by
  refine (mul_le_mul_of_nonneg_right (cost hγ hl hk hb n ((k*j:ℕ):ℤ) j (by rw [Int.natAbs_natCast]))
    (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hy _) (by positivity)

theorem Rated.back (hy : Rated γ Y R) (hγ : 0 < γ) (hl : γ ≤ 1) (hk : b ≤ γ^k)
    (hb : 0 < b) (n : ℤ) (j : ℕ) :
    weight γ n * ‖Y (n - ((k*j:ℕ):ℤ))‖ ≤ (b⁻¹)^j * R := by
  rw [sub_eq_add_neg]
  refine (mul_le_mul_of_nonneg_right (cost hγ hl hk hb n (-((k*j:ℕ):ℤ)) j (by rw [Int.natAbs_neg,Int.natAbs_natCast]))
    (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hy _) (by positivity)

theorem Rated.next (hy : Rated γ Y R) (hγ : 0 < γ) (hl : γ ≤ 1) (hk : b ≤ γ^k)
    (hb : 0 < b) (n : ℤ) :
    weight γ n * ‖Y (n + k)‖ ≤ b⁻¹ * R := by
  simpa only [mul_one,pow_one] using hy.shift hγ hl hk hb n 1

theorem weight_interval (k : ℕ) (h : b < 1) :
    ∀ᶠ γ in 𝓝[<] (1:ℝ), 0 < γ ∧ γ ≤ 1 ∧ b ≤ γ^k := by
  have hh : Tendsto (fun γ : ℝ => γ^k) (𝓝[<] 1) (𝓝 (1^k)) :=
    (continuousAt_id.pow k).tendsto.mono_left nhdsWithin_le_nhds
  rw [one_pow] at hh
  filter_upwards [hh.eventually (le_mem_nhds h),
    (show ∀ᶠ γ : ℝ in 𝓝 1, 0 < γ from lt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with γ hk hγ hl
  exact ⟨hγ,le_of_lt hl,hk⟩

theorem absorb_step (a : ℤ → ℝ) (y : ℤ → ℤ) (h₀ : 0 ≤ q) (hq : q < 1)
    (ha : ∃ M, ∀ n, a n ≤ M) (h : ∀ n, a n ≤ C + q*a (y n)) :
    ∀ n, a n ≤ C/(1-q) := by
  let u := sSup (Set.range a)
  obtain ⟨M,hM⟩ := ha
  have hu : BddAbove (Set.range a) := ⟨M,by rintro _ ⟨n,rfl⟩; exact hM n⟩
  have hb (n : ℤ) : a n ≤ u := le_csSup hu (Set.mem_range_self n)
  have hv : u ≤ C + q*u := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨n,rfl⟩
    exact (h n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb _) h₀))
  intro n
  exact (hb n).trans ((le_div_iff₀ (sub_pos.mpr hq)).mpr (by linarith only [hv]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
