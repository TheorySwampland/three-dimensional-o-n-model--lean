module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Refinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reading the zero coefficient on the moving side. Both real laws
can use the same last-ring recovery theorem, without any high-order
assumption on the stationary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Filter Finset PowerSeries Real

theorem Subword.absolute {Ω I : Type*} {s : Finset Ω} {u : Finset I}
    {q : Ω → ℝ} {z : Ω → I → ℝ} {B : ℝ}
    (h : Subword s q u z B) : Subword s q u (fun x i => |z x i|) B := by
  intro v hv
  simpa only [← Finset.abs_prod, sq_abs] using h v hv

namespace Table

variable {t : Table} {z B K L c : ℝ} {J : ℕ}

/-- Freeze the moving endpoint at its own real ring forecasts. The
unconditional mass and reference have relative constant one. -/
def actual (t : Table) : Table :=
  { t with p := t.q, p_nonneg := t.q_nonneg, leg := fun x i =>
      { t.leg x i with D := 1, U := 1, F := coeff 0 (t.leg x i).f, branch := zero_le_one } }

theorem actual_prediction (t : Table) : t.actual.prediction = t.term 0 :=
  t.term_zero.symm

theorem actual_subword (h : Meet.Marker.Restored t.actual z J B K c) :
    Subword t.atoms t.q t.legs (fun x i => |coeff 0 (t.leg x i).f|) (2*B) :=
  h.subword.absolute

theorem actual_recovery (h : Meet.Marker.Restored t.actual z J B K c) :
    |t.term 0 - z| ≤ (2*B*(1+K))^t.legs.card * exp (-c*J) :=
  (congrArg (fun x => |x - z|) t.actual_prediction.symm).trans_le h.ordinary

/-- At degree zero the path of depth changes may be empty. After the
depth multiple is chosen, the ordinary endpoint error already has
a positive rate uniform in that multiple. -/
theorem actual_adjacent {ι : Type*} {l : Filter ι} {a Z : ι → ℝ}
    {T : ℕ → ι → Table} {v : ℕ → ι → ℝ}
    (ha : Meet.PositiveScale l a) (hb : 1 ≤ B) (hk : 0 ≤ K) (hc : 0 < c)
    (h : ∀ᶠ D in atTop, ∀ᶠ s in l,
      ((T D s).legs.card : ℝ) ≤ L * Meet.window a s ∧
      Meet.Marker.Restored (T D s).actual (Z s) (Meet.depth a D s) B K c ∧
      v D s = (T D s).term 0) :
    Meet.Adjacent l a v Z := by
  let C := 2*B*(1+K)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by linarith only [hb])
    (le_add_of_nonneg_right hk)
  have hhalf : 0 < c / 2 := by positivity
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hhalf
  refine ⟨c / 2, hhalf, ?_⟩
  filter_upwards [h, ht.eventually_ge_atTop (L * log C)] with D hD hd
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [hD, ha.large] with s hs hw
  obtain ⟨hl, hr, hv⟩ := hs
  refine ⟨Meet.depth a D s, le_rfl, fun _ => v D s, rfl, ?_, by simp⟩
  rw [Real.norm_eq_abs, hv, one_mul]
  refine (actual_recovery hr).trans ?_
  have he := mul_le_mul_of_nonneg_right hl (log_nonneg hC)
  rw [mul_right_comm L] at he
  have hs := he.trans (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hw))
  rw [mul_assoc (c/2)] at hs
  have hlow := hs.trans (mul_le_mul_of_nonneg_left (Meet.lower_depth a D s) hhalf.le)
  change C ^ _ * _ ≤ _
  rw [← exp_log (zero_lt_one.trans_le hC), ← exp_natCast_mul, ← exp_add, exp_le_exp]
  linarith only [hlow]

end Table
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
