module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Moment

/-! A fixed number of small patches suffices for every endpoint wall.
Their exponential moment is uniform in the temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Angle
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Tail
open Stage
open Rewire (probability probability_nonneg)
open Classical

variable {A Ω D : Finset Site} {m : Stage} {β σ C K T : ℝ} {d R : ℕ}

private theorem patch (hβ : 0 ≤ β) (hle : β ≤ NonGaussian.betaChi)
    (g : m.Good A Ω) (hT : 1 ≤ T) (hσ : 0 < σ) (hC : 0 ≤ C)
    (hp : Thin.PowerOne σ C K) (hd : 1 ≤ d) (hk : K ≤ d)
    (hprice : C * ((1:ℝ) / d) ^ σ ≤ 1 / (4 * T))
    (hr : d ≤ R) (hb : D ⊆ box (64 * R)) (hf : ∀ x ∈ D, ∀ y ∈ m.F, (R:ℝ) ≤ ‖y-x‖) :
    m.Moment (probability β (XY.freeLaw β Ω) (A := A)) T D (patchCost d) := by
  let r := R / d
  let J := D.image (Patch.index 0 r)
  let piece := Patch.piece D 0 r
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hR : 0 < (R : ℝ) := by exact_mod_cast hd.trans hr
  have hs : 1 ≤ r := Nat.div_pos hr hd
  have hmul : (r:ℝ) * d ≤ R := by exact_mod_cast Nat.div_mul_le_self R d
  have hK : K * r ≤ R :=
    (mul_le_mul_of_nonneg_right hk (by positivity)).trans ((mul_comm _ _).trans_le hmul)
  have hcost : C * ((r : ℝ) / R) ^ σ ≤ 1 / (4 * T) := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hσ.le) hC)
      hprice
    rwa [div_le_div_iff₀ hR hd', one_mul]
  have hpiece (i : ↥J) :
      m.Small (probability β (XY.freeLaw β Ω) (A := A)) T (piece i) := by
    obtain ⟨x, hx, hxy⟩ := Patch.center i
    refine small hβ hle g (Finset.disjoint_left.mpr ?_) (zero_lt_one.trans_le hT) ?_
    · intro y hy hy'
      have h := hf y (Patch.subset i hy) y hy'
      simp only [sub_self, norm_zero, not_le.mpr hR] at h
    · intro U _
      have hh := hp r R hs hK x Ω (U ∩ piece i) (U ∩ m.F)
        (fun _ hy => Critical.mem_box_norm.mp (hxy _ (Finset.mem_inter.mp hy).2))
        (fun _ hy => hf _ (Patch.subset i hx) _ (Finset.mem_inter.mp hy).2)
      exact fun t ht => (hh t ht).trans hcost
  have hn : 0 ≤ (probability β (XY.freeLaw β Ω) (A := A)) :=
    fun _ => probability_nonneg hβ _ _
  have h := Moment.cover hn hT Finset.univ piece (fun i _ => hpiece i)
  refine Moment.le hn hT h ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := Patch.cover 0 r x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  · rw [Finset.card_univ]
    refine pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Patch.count ?_)
    intro x hx
    rw [sub_zero, mul_assoc]
    exact box_le_box (Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ R hd).le) (hb hx)

theorem moment (hβ : 0 ≤ β) (hle : β ≤ NonGaussian.betaChi)
    (g : m.Good A Ω) (hT : 1 ≤ T) (hσ : 0 < σ) (hC : 0 ≤ C)
    (hp : Thin.PowerOne σ C K) (hd : 1 ≤ d) (hk : K ≤ d)
    (hprice : C * ((1:ℝ) / d) ^ σ ≤ 1 / (4 * T))
    (hr : d ≤ R) (hb : D ⊆ box (64 * R)) (hf : ∀ x ∈ D, ∀ y ∈ m.F, (R:ℝ) ≤ ‖y-x‖)
    (N : BondState A → ℕ) (hc : ∀ ω, N ω ≤ (m.arms m.V D ω).card) :
    (∑ ω, T ^ N ω * probability β (XY.freeLaw β Ω) ω) ≤ patchCost d := by
  have h := patch hβ hle g hT hσ hC hp hd hk hprice hr hb hf _ _ g.valid
  rw [total hβ, mul_one] at h
  exact le_trans (Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (hc ω)) (probability_nonneg hβ _ _)) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End
end
