module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Depth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a logarithmic depth, every fixed coefficient has the same loss of at most one inverse speed. This keeps the last rebase order free after the depth is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open Meet.Weight (actual start)
open Real (exp)
open scoped Topology Ring

variable {l : Filter ℕ} {w J : ℕ → ℝ}
    {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

def Growth (l : Filter ℕ) (w J : ℕ → ℝ)
    (K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) : Prop :=
  ∀ n ε, 0 < ε → ∃ m : ℕ, ∃ M ≥ (0:ℝ), ∀ᶠ s in l, ∀ i j : ℕ,
    m ≤ j → 4*i ≤ j → j ≤ actual w J s → ‖K i j s n‖ ≤ M * exp (ε * j)

theorem price_log (hw : PositiveScale l w) (b : ℕ) :
    ∃ ε > (0:ℝ), ∀ᶠ s in l, ∀ i ≤ depth w b s, exp (ε*i) * w s ≤ exp 1 := by
  let ε := (b+1 : ℝ)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have he : ∀ᶠ s in l, ε * depth w b s ≤ ((1:ℕ) : ℝ) * window w s := by
    filter_upwards [hw.upper_depth b] with s hs
    refine (mul_le_mul_of_nonneg_left hs hε.le).trans_eq ?_
    rw [← mul_assoc,show ε * (b+1 : ℝ) = 1 from inv_mul_cancel₀ (by positivity),Nat.cast_one]
  refine ⟨ε,hε,?_⟩
  filter_upwards [hw.pos,hw.growth 1 he] with s hp hs i hi
  rw [Nat.cast_one,pow_one] at hs
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hε.le)) hp.le).trans hs

theorem actual_coarse (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hK : RefinedField l w J K) (b : ℕ) :
    Coarse (selected l w b) (w ∘ Prod.fst) 1 (actualRow w J K 0 0) := by
  intro n
  obtain ⟨ε,hε,he⟩ := price_log hw b
  obtain ⟨C,hC,h⟩ := hK.bound hw hJ ε hε n
  have hr := Contact.room hw hJ.nonneg hJ.room
  refine ⟨C * exp 1 + 1,by positivity,selected_iff.mpr ?_⟩
  filter_upwards [h,he,hw.pos,hw.upper_depth b,hr.graphs (b+1)] with s hs ht hp hu hg i hi
  have hth : (i:ℝ) ≤ Meet.Weight.threshold w J s := by
    rw [Nat.cast_add,Nat.cast_one] at hg
    exact (Nat.cast_le.mpr hi).trans (hu.trans hg)
  have h₀ := hs i
  rw [lagCut,ite_eq_left hth] at h₀
  rw [pow_one]
  refine (mul_le_mul_of_nonneg_right h₀ hp.le).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (ht i hi) hC).trans (le_add_of_nonneg_right zero_le_one)

theorem Growth.coarse (h : Growth l w J K)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J) (b : ℕ) :
    ∀ᶠ D in atTop, Coarse (selected l w b) (w ∘ Prod.fst) 1 (depthRow w K D 0 0 0) := by
  have hr := Contact.room hw hJ.nonneg hJ.room
  filter_upwards [eventually_ge_atTop (4*(b+1))] with D hD n
  obtain ⟨ε,hε,he⟩ := price_log hw D
  obtain ⟨m,M,hM,hm⟩ := h n ε hε
  have h₀ : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  refine ⟨M * exp 1 + 1,by positivity,selected_iff.mpr ?_⟩
  filter_upwards [hm,he,hw.pos,hw.upper_depth b,hr.interior D,
    hw.window_top.eventually_ge_atTop m,hw.large] with s hs ht hp hu hi hl ha i hb
  have h₁ := zero_le_one.trans ha
  have h₂ : m ≤ depth w D s :=
    Nat.cast_le.mp (hl.trans ((le_mul_of_one_le_left h₁ h₀).trans (lower_depth w D s)))
  have h₃ : 4*i ≤ depth w D s := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ (lower_depth w D s)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) h₁)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hb).trans hu) (Nat.cast_nonneg _)
  rw [pow_one]
  refine (mul_le_mul_of_nonneg_right (hs i _ h₂ h₃ hi) hp.le).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (ht _ le_rfl) hM).trans (le_add_of_nonneg_right zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
