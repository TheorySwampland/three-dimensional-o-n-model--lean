module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Husk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Payment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform compensation for the ladders and both endpoint chains.
One constant covers all lengths and all words in the templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter

namespace Frame

variable {κ : Type} (F : Frame κ)

/-- The two legs used to read the change of units. -/
def gaugePair (m : ℕ) (j : Fin 2) : Family :=
  couple (if j = 0 then F.ends.unit else F.finer m * F.ends.unit) F.ends.unit

/-- The largest width in the calculation. -/
def fee (w : Family) : ℝ := load F.ratio.val F.cost 1 w

/-- None of the coefficients of the reference equations are truncated. -/
structure Paid (N : Tuning κ) (K : ℝ) : Prop where
  bridge : ∀ i j a b n, |F.rung n * (F.ends.left a i * F.ends.right b j)| *
    F.fee (F.bridge i j n) ≤ K
  vacuum : ∀ i n, |F.puff n| * F.fee (F.vacantChain i n) ≤ K
  point : ∀ i c n, |F.puff n| * F.fee (F.pointChain N i c n) ≤
    K * F.diagram.amp (Frame.rooted (F.sample N i c))
  probe : ∀ i a c, |F.ends.left a i| * F.fee (Frame.rooted (F.sample N i c)) ≤ K
  outer : ∀ i a, |F.ends.left a i| ≤ K
  long : ∀ j, F.fee (F.gaugePair F.long j) ≤ K
  fine : ∀ j, F.fee (F.gaugePair N.finer j) ≤ K
  apart : ∀ j, F.fee (F.gaugePair N.apart j) ≤ K
  soft : ∀ j, F.fee (F.gaugePair N.soft j) ≤ K

theorem puff_le (n : ℕ) : |F.puff n| ≤ 1 * (4 * F.ratio.val^3)^n := by
  have hB : 0 < F.ratio.val := F.ratio.property
  rw [puff,abs_of_pos (by positivity),one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (by norm_num) (le_self_pow₀ F.ratio_ge (by decide : 3 ≠ 0)) hB.le (by norm_num)) n

theorem rung_eq (m : ℝ) (n : ℕ) :
    |F.rung (n+1) * m| = (F.ratio.val^3 * |m|) * (4 * F.ratio.val^3)^n := by
  have hB : 0 < F.ratio.val := F.ratio.property
  rw [abs_mul,rung,abs_of_pos (by positivity),pow_mul,pow_succ,mul_pow]
  ring

end Frame

namespace Fit

variable {κ : Type} {F : Frame κ} {ε : ℝ} {N : Tuning κ}
    (h : Fit F) (hε : 0 < ε) (hε₀ : ε ≤ 1) (hε₁ : ε*4 ≤ F.ends.unit.val)
include h hε hε₀ hε₁

theorem bridge_fee (hε₂ : ε*F.ratio.val ≤ F.ends.unit.val) (i j : Fin F.ends.count) (a b : κ) :
    ∀ᶠ K : ℝ in atTop, ∀ n, |F.rung n * (F.ends.left a i * F.ends.right b j)| *
      F.fee (F.bridge i j n) ≤ K := by
  let m := F.ends.left a i * F.ends.right b j
  let L := 1 + (F.ends.outer i).size + (F.ends.inner j).size
  filter_upwards [eventually_ge_atTop (|F.rung 0 * m| * F.fee (F.bridge i j 0)),
    eventually_ge_atTop ((F.ratio.val^3 * |m|) * ceiling F.cost ε L)] with K h₀ h₁ n
  cases n with
  | zero => exact h₀
  | succ n =>
    have hB : 0 < F.ratio.val := F.ratio.property
    exact ((h.span_bridge hε₀ hε₁ hε₂ i j n).pay F.ratio_ge h.growth F.cost_pos hε hε₀
      hB (F.size_bridge i j n) (F.count_bridge i j n)
      (mul_nonneg (pow_nonneg hB.le _) (abs_nonneg m)) (F.rung_eq m n).le).trans h₁

theorem vacuum_fee (i : Fin F.ends.count) :
    ∀ᶠ K : ℝ in atTop, ∀ n, |F.puff n| * F.fee (F.vacantChain i n) ≤ K := by
  filter_upwards [eventually_ge_atTop (1 * ceiling F.cost ε (1 + (F.ends.outer i).size))] with K hK n
  exact ((h.span_vacantChain hε₀ hε₁ i n).pay F.ratio_ge h.growth F.cost_pos hε hε₀
    one_pos (F.size_vacantChain i n) (F.count_vacantChain i n) zero_le_one (F.puff_le n)).trans hK

theorem point_fee (hs : F.Soft N)
    (hε₂ : ε*(F.finer N.core).val ≤ (F.finer N.soft).val) (i : Fin F.ends.count) (c : Fin 2) :
    ∀ᶠ K : ℝ in atTop, ∀ n, |F.puff n| * F.fee (F.pointChain N i c n) ≤
      K * F.diagram.amp (Frame.rooted (F.sample N i c)) := by
  let L := (F.ends.outer i).size + (1 + 1)
  filter_upwards [eventually_ge_atTop ((1 * ceiling F.cost ε L) /
    F.diagram.amp (Frame.rooted (F.sample N i c)))] with K hK n
  exact ((h.span_pointChain hs hε₀ hε₁ hε₂ i c n).pay F.ratio_ge h.growth F.cost_pos hε hε₀
    (F.innerUnit N n).property (F.size_pointChain N i c n) (F.count_pointChain N i c n)
      zero_le_one (F.puff_le n)).trans ((div_le_iff₀ (F.diagram.pos _)).mp hK)

omit hε hε₀ hε₁ in
theorem paid [Fintype κ] (hs : F.Soft N) : ∀ᶠ K : ℝ in atTop, F.Paid N K := by
  have hpos := F.ends.unit.property
  have hr := F.ratio.property
  have hc := (F.finer N.core).property
  have hf := (F.finer N.soft).property
  let e := min (min 1 (F.ends.unit.val / 4)) (min (F.ends.unit.val / F.ratio.val)
    ((F.finer N.soft).val / (F.finer N.core).val))
  have he : 0 < e := lt_min (lt_min one_pos (div_pos hpos (by norm_num)))
    (lt_min (div_pos hpos hr) (div_pos hf hc))
  have he₀ : e ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have he₁ : e*4 ≤ F.ends.unit.val := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp
    ((min_le_left _ _).trans (min_le_right _ _))
  have he₂ : e*F.ratio.val ≤ F.ends.unit.val :=
    (le_div_iff₀ hr).mp ((min_le_right _ _).trans (min_le_left _ _))
  have he₃ : e*(F.finer N.core).val ≤ (F.finer N.soft).val :=
    (le_div_iff₀ hc).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hpair (m : ℕ) : ∀ᶠ K : ℝ in atTop, ∀ j, F.fee (F.gaugePair m j) ≤ K :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr
    fun a => eventually_all.mpr fun b => h.bridge_fee he he₀ he₁ he₂ i j a b,
    eventually_all.mpr (h.vacuum_fee he he₀ he₁),
    eventually_all.mpr fun i => eventually_all.mpr (h.point_fee he he₀ he₁ hs he₃ i),
    eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun c =>
      eventually_ge_atTop (|F.ends.left a i| * F.fee (Frame.rooted (F.sample N i c))),
    eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_ge_atTop |F.ends.left a i|,
    hpair F.long,hpair N.finer,hpair N.apart,hpair N.soft]
      with K hb hv hp hp' ho h₁ h₂ h₃ h₄ using ⟨hb,hv,hp,hp',ho,h₁,h₂,h₃,h₄⟩

end Fit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
