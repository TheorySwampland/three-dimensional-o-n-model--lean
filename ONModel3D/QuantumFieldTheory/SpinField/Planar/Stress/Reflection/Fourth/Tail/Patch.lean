module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # A bounded number of angular patches for a family of collars -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

open WallGate WallGate.Angle
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal)

namespace Stage

variable {A Ω U D : Finset Site} {m : Stage} {ω τ : BondState A}
    {H : Finset (BondState A)}

variable {σ C K T : ℝ} {d R : ℕ}

theorem choose_divisor (hσ : 0 < σ) (C K : ℝ) (hT : 0 < T) :
    ∃ d : ℕ, 1 ≤ d ∧ K ≤ d ∧ C * ((1:ℝ) / d) ^ σ ≤ 1 / (4 * T) := by
  have h : Tendsto (fun n : ℕ => C * ((1:ℝ) / n) ^ σ) atTop (𝓝 0) := by
    have hh := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).rpow_const (p := σ) (.inr hσ.le)
    simpa only [Real.zero_rpow hσ.ne', mul_zero] using hh.const_mul C
  exact ((eventually_ge_atTop 1).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop K)).and
      (h.eventually (ge_mem_nhds (by positivity : (0:ℝ) < 1 / (4 * T)))))).exists

def patchCost (d : ℕ) : ℝ := 2 ^ ((2 * (64 * d) + 1) ^ 3)

theorem patchCost_pos (d : ℕ) : 0 < patchCost d := by
  unfold patchCost
  positivity

theorem Good.moment (g : m.Good A Ω) (hT : 1 ≤ T)
    (hσ : 0 < σ) (hC : 0 ≤ C) (hp : Thin.PowerOne σ C K)
    (hd : 1 ≤ d) (hk : K ≤ d) (hprice : C * ((1:ℝ) / d) ^ σ ≤ 1 / (4 * T))
    (hr : d ≤ R) (hb : D ⊆ box (64 * R)) (hf : ∀ x ∈ D, ∀ y ∈ m.F, (R:ℝ) ≤ ‖y-x‖) :
    m.Moment (Band.weight (Report.freeLaw Ω) (A := A)) T D (patchCost d) := by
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
      m.Small (Band.weight (Report.freeLaw Ω) (A := A)) T (piece i) := by
    obtain ⟨x, hx, hxy⟩ := Patch.center i
    refine g.small (Finset.disjoint_left.mpr ?_) (zero_lt_one.trans_le hT) ?_
    · intro y hy hy'
      have h := hf y (Patch.subset i hy) y hy'
      simp only [sub_self, norm_zero, not_le.mpr hR] at h
    · intro U _
      have hh := hp r R hs hK x Ω (U ∩ piece i) (U ∩ m.F)
        (fun _ hy => Critical.mem_box_norm.mp (hxy _ (Finset.mem_inter.mp hy).2))
        (fun _ hy => hf _ (Patch.subset i hx) _ (Finset.mem_inter.mp hy).2)
      exact fun t ht => (hh t ht).trans hcost
  have hn : 0 ≤ (Band.weight (Report.freeLaw Ω) (A := A)) :=
    fun _ => Band.weight_nonneg _ _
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

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
