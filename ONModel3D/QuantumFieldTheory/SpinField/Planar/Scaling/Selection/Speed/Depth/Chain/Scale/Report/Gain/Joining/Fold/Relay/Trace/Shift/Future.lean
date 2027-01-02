module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Late
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stay inside the actual survey window when moving the visit by a fixed multiple of its logarithmic depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift

open Filter Real Meet TreeJet
open Meet.Weight (actual)
open scoped Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ} {c : ℕ} {j : ℕ → ℕ}

def forward (c : ℕ) (j : ℕ → ℕ) (s : ℕ) := s + (c-1)*j s

theorem future (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hu : Depth.Uniform l w 4) (hn : ∀ s, 0 ≤ w s) (hc : 1 ≤ c) (D : ℕ)
    (hd : ∀ᶠ s in l, (j s:ℝ) ≤ D*window w s) (hj : Tendsto j l atTop) :
    (∀ᶠ s in l, c*j s ≤ actual w J s) ∧
      Tendsto (fun s => (forward c j s,c*j s)) l (late l (actual w J)) := by
  let L := c*D
  have hb : ∀ᶠ s in l, (↑(c*j s):ℝ) ≤ L*window w s := by
    filter_upwards [hd] with s hs
    rw [Nat.cast_mul,show L = c*D from rfl,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  have hr := (Contact.room hw hJ.nonneg hJ.room).interior
  have h₀ : ∀ᶠ s in l, c*j s ≤ actual w J s := by
    filter_upwards [hb,hr L] with s hs ht
    exact (Nat.cast_le.mp (hs.trans (lower_depth w L s))).trans ht
  have hs : ∀ᶠ s in l, (Nat.dist s (forward c j s):ℝ) ≤ 1*actual w J s := by
    filter_upwards [h₀] with s ht
    rw [one_mul]
    refine Nat.cast_le.mpr (le_trans ?_ ht)
    rw [forward,Nat.dist_eq_sub_of_le (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have he := hJ.moves hw hs
  have ht : Tendsto (fun s => c*j s) l atTop :=
    tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left _ hc) hj
  refine ⟨h₀,tendsto_inf.mpr ⟨he.prodMk ht,tendsto_principal.mpr ?_⟩⟩
  let δ := 1/(4*((L:ℝ)+1))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hw.window_top.eventually_ge_atTop (4*log 4),hw.pos,hw.large,he.eventually hw.pos,
    he.eventually (hr (L*2)),hJ.growth hw hu (by norm_num) hn hδ 1,hs,hb]
    with s hx hp h₁ hp' ht' hg hs' hb'
  have h₂ : (Nat.dist s (forward c j s):ℝ) ≤ L*window w s := by
    refine le_trans ?_ hb'
    rw [forward,Nat.dist_eq_sub_of_le (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.sub_le ..))
  have h₃ : δ*Nat.dist s (forward c j s) ≤ window w s/4 := by
    rw [show δ = 1/(4*((L:ℝ)+1)) from rfl,one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [h₂,h₁]
  have h₄ := log_le_log hp' (hg _ hs').1
  rw [log_mul (by positivity) (exp_pos _).ne',log_mul (by norm_num) hp.ne',log_exp] at h₄
  have h₅ : window w s ≤ 2*window w (forward c j s) := by
    unfold window at *
    linarith only [h₄,h₃,hx]
  refine (Nat.cast_le.mp (hb'.trans (le_trans (mul_le_mul_of_nonneg_left h₅
    (Nat.cast_nonneg _)) ?_))).trans ht'
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using lower_depth w (L*2) (forward c j s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift
end
