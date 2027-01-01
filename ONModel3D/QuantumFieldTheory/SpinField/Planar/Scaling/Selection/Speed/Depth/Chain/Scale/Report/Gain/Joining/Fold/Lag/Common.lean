module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Selected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The logarithmic depth and its successor lie inside the physical depth at both visits. Use the same depth for change of center, and one extra cell at the next visit for transport. -/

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

theorem shared (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (D d : ℕ) :
    ∀ᶠ s in l, depth w D s + d ≤ actual w J s ∧
      depth w D s + d ≤ actual w J (s+1) := by
  have hr := Contact.room hw hJ.nonneg hJ.room
  have ht := Contact.shifted hw hJ le_rfl
  let M := D+1+d
  filter_upwards [hw.upper_depth D,hw.large,next_log hw hJ hn,
    hr.interior M,ht.eventually (hr.interior (M*2))] with s hs hl he h₀ h₁
  have h : ((depth w D s + d:ℕ):ℝ) ≤ M * window w s := by
    rw [Nat.cast_add]
    refine (add_le_add hs (le_mul_of_one_le_right (Nat.cast_nonneg d) hl)).trans_eq ?_
    unfold M
    push_cast
    ring
  refine ⟨(Nat.cast_le.mp (h.trans (lower_depth w M s))).trans h₀,?_⟩
  refine (Nat.cast_le.mp (h.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg M)).trans ?_))).trans h₁
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using lower_depth w (M*2) (s+1)

theorem enters (hw : PositiveScale l w) {C : ℝ} (hC : 1 ≤ C) (b e : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, ∀ i ≤ depth w b s,
      Meet.Weight.start C ((i+e:ℕ):ℝ) ≤ depth w D s := by
  filter_upwards [Meet.Weight.valid hC hw (b+1+e)] with D hd
  filter_upwards [hd,hw.upper_depth b,hw.large] with s hs ht hl i hi
  apply hs
  rw [Nat.cast_add]
  refine (add_le_add ((Nat.cast_le.mpr hi).trans ht)
    (le_mul_of_one_le_right (Nat.cast_nonneg e) hl)).trans_eq ?_
  push_cast
  ring

def depthRow (w : ℕ → ℝ) (K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ)))
    (D t e d : ℕ) : Family (ℕ × ℕ) X (Flow.Column X (ι → ℝ)) :=
  fun z => K (z.2+e) (depth w D z.1+d) (z.1+t)

def actualRow (w J : ℕ → ℝ) (K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ)))
    (t e : ℕ) : Family (ℕ × ℕ) X (Flow.Column X (ι → ℝ)) :=
  fun z => rawColumn w J K (z.2+e) (z.1+t)

theorem compare_row (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (hK : RefinedField l w J K)
    (b n N t e d : ℕ) (ht : t ≤ 1) :
    ∀ᶠ D in atTop, (fun z => depthRow w K D t e d z n - actualRow w J K t e z n)
      =O[selected l w b] fun z => w z.1 ^ N := by
  obtain ⟨C,hC,c,hc,B,hB,h⟩ := hK.compare_depth n
  have hvisit : ∀ᶠ s in l, ∀ i j : ℕ, Meet.Weight.start C i ≤ j → j ≤ actual w J (s+t) →
      ‖K i j (s+t) n - rawColumn w J K i (s+t) n‖ ≤ B * exp (-c*j) := by
    rcases Nat.eq_zero_or_pos t with h₀|h₀
    · subst t
      exact h
    rw [show t = 1 by omega]
    exact (Contact.shifted hw hJ le_rfl).eventually h
  filter_upwards [enters hw hC b e,hw.decay hc (lower_depth w) N] with D he hd
  refine IsBigO.trans (IsBigO.of_bound B ?_) (hd.comp_tendsto selected_first)
  rw [selected_iff]
  filter_upwards [he,shared hw hJ hn D d,hvisit] with s hs hu hv i hi
  have htop : depth w D s + d ≤ actual w J (s+t) := by
    rcases Nat.eq_zero_or_pos t with h₀|h₀
    · subst t
      exact hu.1
    rw [show t = 1 by omega]
    exact hu.2
  have hdepth := (hs i hi).trans (Nat.le_add_right _ d)
  refine (hv _ _ hdepth htop).trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [Function.comp_apply,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.le_add_right _ _)) (neg_nonpos.mpr hc.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
