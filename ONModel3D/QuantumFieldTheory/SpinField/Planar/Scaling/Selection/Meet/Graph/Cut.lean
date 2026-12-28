module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Estimate
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass the individual word and inverse estimates through one common
family of weighted template integrals, without a cutoff-dependent cost
at each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open Asymptotics Real

variable {ι E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {l : Filter ι}
    {y : ι → E} {a : ι → ℝ} {Z : ι → T}
    {p : ι → FormalMultilinearSeries ℝ E T} {U : ι → T →L[ℝ] T}
    {S : ι → Assembly T} {L H c : ℝ} {D : ℕ}

/-- At one fixed depth multiple all three tables are computed on the
same cut expansion. The cost per slot and the total variation depend on
the graph complexity bound, not on the final order. -/
structure Cut (l : Filter ι) (y : ι → E) (a : ι → ℝ) (Z : ι → T)
    (U : ι → T →L[ℝ] T) (p : ι → FormalMultilinearSeries ℝ E T)
    (S : ι → Assembly T) (L H c : ℝ) (D : ℕ) : Prop where
  homogeneous : ∀ i, ∀ᶠ s in l, term p i y s = (S s).collect ((S s).coefficient i)
  target : ∀ᶠ s in l, U s (Z s) = (S s).target
  cost : ∀ᶠ s in l, (S s).Bounded (exp (L * window a s))
  last : ∀ᶠ s in l, ∀ x, ((S s).piece x).Recovered
    (exp (H * window a s - c * depth a D s))
  moving : ∀ R : ℕ, ∀ᶠ m in atTop, ∀ᶠ s in l, ∀ x,
    ((S s).piece x).Accurate m (√(a s))⁻¹ (a s ^ R)

theorem Cut.read (h : Cut l y a Z U p S L H c D) (m : ℕ) :
    ∀ᶠ s in l, jet p m y s = (S s).readout m := by
  filter_upwards [(eventually_all_finset (range (m+1))).mpr
    fun i _ => h.homogeneous i] with s hs
  exact sum_congr rfl hs

theorem Cut.accurate (h : Cut l y a Z U p S L H c D)
    (ha : PositiveScale l a) (hH : 0 ≤ H) (R : ℕ) :
    ∀ᶠ m in atTop, (fun s => jet p m y s - (S s).prediction) =O[l]
      fun s => exp ((2*L + H) * window a s) * a s ^ R := by
  filter_upwards [h.moving R, eventually_ge_atTop (2*R)] with m hm hm'
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [ha.pos, ha.large, ha.zero.eventually_le_const zero_lt_one,
    h.cost, h.read m, hm] with s hs hl hu hb he hh
  have hp := Real.sqrt_pos.mpr hs
  have ht : √(a s) ≤ 1 := by simpa using Real.sqrt_le_sqrt hu
  have hδ : (((√(a s))⁻¹)⁻¹)^(m+1) ≤ a s ^ R := by
    rw [inv_inv]
    apply le_trans (pow_le_pow_of_le_one hp.le ht (hm'.trans (Nat.le_succ _)))
    rw [pow_mul, Real.sq_sqrt hs.le]
  rw [he]
  refine (hb.compare (exp_pos _).le ((one_le_inv₀ hp).mpr ht)
    hδ (pow_le_one₀ hs.le hu) hh).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs.le R)
  rw [sq, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [mul_nonneg hH (zero_le_one.trans hl)])

theorem Cut.restored (h : Cut l y a Z U p S L H c D)
    (hu : ∀ᶠ s in l, exp (H * window a s - c * depth a D s) ≤ 1) :
    (fun s => (S s).prediction - U s (Z s)) =O[l]
      fun s => exp ((2*L + H) * window a s - c * depth a D s) := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [h.target, h.cost, h.last, hu] with s ht hb hl he
  rw [ht]
  refine (hb.recover (exp_pos _).le (exp_pos _) he hl).trans_eq ?_
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

/-- Prepare the two estimates at common depth in the weighted table
space, starting only with bounds for individual slots. -/
theorem prediction {cut : ℕ → ι → T →L[ℝ] T}
    {layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T} (ha : PositiveScale l a)
    (h : ∀ B, ∃ L H c : ℝ, 0 ≤ H ∧ 0 < c ∧ ∀ᶠ D in atTop, ∃ S,
      Cut l y a Z (cut B) (layer B D) S L H c D) :
    Prediction l y a Z cut layer := by
  intro B
  obtain ⟨L, H, c, hH, hc, hd⟩ := h B
  refine ⟨2*L+H, c, hc, ?_⟩
  filter_upwards [hd, ha.gain hc H 1] with D hD hg
  obtain ⟨S, hs⟩ := hD
  have ht := hg.trans_tendsto (by simpa only [pow_one] using ha.zero)
  exact ⟨fun s => (S s).prediction, hs.restored (ht.eventually_le_const zero_lt_one),
    hs.accurate ha hH⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
