module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Local.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Local.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the actual calibrated trial on every quadratic box with a single constant for all layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Filter Finset Reference Carrier Growth
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Meet.Taylor (table)
open Shield.Frontier.Letter (Register)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Topology Classical

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m L M : ℕ} {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {η C F : ℝ} {q₀ : Letters B} {hq : Trace.Strict q₀} {X : Type}

variable [Nonempty B] [l.NeBot] {U : Type} [Fintype U]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Carrier.Balance.Track B ρ J b G}
    {q : ℕ → Letters B} {u : ∀ j, ℕ → (E₀ j).State → Site → U}
    {β : Group3 →* Equiv.Perm B} {K : Channel (width m) B} {hc : Meet.Mixing.Interior K}
    {N : ℕ} {D₀ κ : ℝ} {c : Calibration.Series β hc N D₀}


theorem RestrictedActual.localAt (h : RestrictedActual X l E₀ hq L M η C F)
    (hp : Private.Path l E₀ t u c q κ)
    (hC : 0 ≤ C) (hη : 0 < η) (ht : 2*L*C*η ≤ 1)
    (hF : 0 ≤ F) (hm : 1 ≤ m) (hM : 0 < M) :
    LocalAt hp.strict hq (width m) M (boxPrice F η) := by
  intro i n hn
  let b := (width m:ℝ)
  let d := ((b^M)⁻¹)^i
  have hb : 2 ≤ b := by
    unfold b
    exact_mod_cast (show 2 ≤ width m by unfold width; omega)
  have hb₀ := zero_lt_two.trans_le hb
  have hd : 0 < d := by unfold d; positivity
  have hu := quadratic_box_card.choose_spec.2 b hb i n hn
  have hK := boxAllowance_pos
  apply near_of_small (pow_pos (div_pos hη hK) 2) hd.le
  intro hs f hf
  have hc := quadratic_small hb hM hη (Nat.cast_nonneg _) hu hs
  have h₀ := quadratic_nonempty n
  have h₁ : 0 < ((box n).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h₀)
  have hx : (b^(i/2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans hb))
  have hz := h.retained hp hC hη ht i (box n) (Critical.Cut.box_subset hn) h₀ hc
  have hc' : ((box n).card:ℝ)*((b^(i/2))⁻¹*d) ≤ η :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd.le hx) h₁.le).trans hc
  refine (hz.bound hF (by positivity) hc' f hf).trans ?_
  rw [mul_assoc (_ * _ / _) boxAllowance]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hu) hd.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
