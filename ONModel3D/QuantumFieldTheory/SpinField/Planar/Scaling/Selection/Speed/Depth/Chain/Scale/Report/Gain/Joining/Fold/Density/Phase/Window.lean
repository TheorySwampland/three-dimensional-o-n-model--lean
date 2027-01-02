module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Limit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A signed visit as far away as the retained logarithmic depth still has room for two such depths. The same observation covers all these visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Meet Network Selection.Path Selection.Path.Series
open Meet.Weight (actual)
open Real (exp log)
open scoped Classical Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ} {X ι : Type} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

theorem nearby (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    {P : ℕ → Prop} (h : ∀ᶠ s in l, P s) :
    ∀ᶠ s in l, ∀ t : ℤ, t.natAbs ≤ actual w J s → P (move t s) := by
  filter_upwards [hJ.contains hw h 1] with s hs t ht
  rw [one_mul] at hs
  exact Depth.inside ((show Nat.dist s (move t s) ≤ actual w J s by
    unfold Nat.dist move; omega).trans_lt (Nat.cast_lt.mp hs))

theorem room (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hu : Depth.Uniform l w 4) (hn : ∀ s, 0 ≤ w s) (D : ℕ) :
    ∀ᶠ s in l, depth w D s ≤ actual w J s ∧
      ∀ t : ℤ, t.natAbs ≤ depth w D s → 2*depth w D s ≤ actual w J (move t s) := by
  let L : ℕ := D+1
  let δ := 1/(4*(L:ℝ))
  have hd : 0 < δ := by unfold δ L; positivity
  have hr := (Contact.room hw hJ.nonneg hJ.room).interior
  filter_upwards [hw.window_top.eventually_ge_atTop (4*log 4),hw.pos,hw.upper_depth D,hr D,
    nearby hw hJ hw.pos,nearby hw hJ (hr (4*L)),hJ.growth hw hu (by norm_num) hn hd 1]
    with s hx hp hb h₀ hp' ht hg
  refine ⟨h₀,fun t h => ?_⟩
  have h₁ := h.trans h₀
  have hd₀ : (depth w D s:ℝ) ≤ L*window w s := by
    simpa only [L,Nat.cast_add,Nat.cast_one] using hb
  have h₂ : Nat.dist s (move t s) ≤ depth w D s := by unfold Nat.dist move; omega
  have h₃ : δ*Nat.dist s (move t s) ≤ window w s/4 := by
    rw [show δ = 1/(4*(L:ℝ)) from rfl,one_div,inv_mul_le_iff₀ (by unfold L; positivity)]
    linarith only [(Nat.cast_le (α := ℝ) |>.mpr h₂).trans hd₀]
  have h₄ := Real.log_le_log (hp' _ h₁) (hg _ (by
    rw [one_mul]
    exact Nat.cast_le.mpr (h₂.trans h₀))).1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_mul (by norm_num) hp.ne',
    Real.log_exp] at h₄
  have h₅ : window w s ≤ 2*window w (move t s) := by
    unfold window at *
    linarith only [h₄,h₃,hx]
  refine le_trans (Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (lower_depth w (4*L) (move t s)))) (ht _ h₁)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [hd₀,mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α := ℝ) L)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
