module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer a fixed shift of the detected signal to the observation
time. Shifting both times by the same amount preserves the weight
exactly. Subsequence tests suffice at the detected peaks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Critical Filter MeasureTheory NonGaussian Real
open scoped Topology

/-- The lower bound only has to occur along each sequence of peaks
that realizes this one magnetic limit. -/
def Persistent (Y : ℝ → FieldLaw 2) (Q : FieldLaw 2)
    (b : ℝ → ℝ) (t₀ η γ c : ℝ) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
    (∀ i, exponential b t₀ η (s i) ≤ 2 * b (s i)) →
    (∀ i, error γ (s i) ≤ b (s i)) →
    Tendsto (Y ∘ s) atTop (𝓝 Q) → ∀ q : ℝ, ∃ᶠ i in atTop, c * b (s i) ≤ b (s i + q)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {b : ℝ → ℝ} {s₀ ℓ t₀ β γ η B c : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hβ' : β < 1) (hη : 0 < η)
    (hb : ∀ t ≥ t₀, 0 ≤ b t) (hB : ∀ t ≥ t₀, b t ≤ B)
    (hH : Envelope (exponential b t₀ η) ℓ)
    (hv : ∀ i, Bound (exponential b t₀ η) β (measurement ν S p i ∘ spacing))
    (hγ : β < γ) (hc : 0 < c)

private theorem same_shift {t s q : ℝ} (hη : 0 < η)
    (hb : ∀ t ≥ t₀, 0 ≤ b t) (hB : ∀ t ≥ t₀, b t ≤ B)
    (hc : 0 < c) (hs : t₀ ≤ s+q)
    (hm : exponential b t₀ η t ≤ 2 * exp (-η * |s - t|) * b s)
    (hd : c * b s ≤ b (s+q)) :
    c * exponential b t₀ η t ≤ 2 * exponential b t₀ η (t+q) := by
  have hp := le_exponential hη.le hb hB (t+q) hs
  rw [add_sub_add_right_eq_sub] at hp
  calc
    _ ≤ c * (2 * exp (-η * |s - t|) * b s) := mul_le_mul_of_nonneg_left hm hc.le
    _ = 2 * (exp (-η * |s - t|) * (c * b s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hd (exp_pos _).le).trans hp) two_pos.le

include hν hS hp hℓ hβ hβ' hη hb hB hH hv hγ hc

theorem Persistent.shift
    (h : Persistent (law ν S (probeUnit ν S p) ∘ spacing) Q b t₀ η γ c) (q : ℝ) :
    ∀ᶠ n in visit ν S p Q s₀ ℓ, error β (time s₀ ℓ n) ≤ exponential b t₀ η (time s₀ ℓ n) →
      c * exponential b t₀ η (time s₀ ℓ n) ≤ 2 * exponential b t₀ η (time s₀ ℓ n + q) := by
  have : (visit ν S p Q s₀ ℓ).IsCountablyGenerated :=
    probe_visit_countablyGenerated hν hS hp (vanishing_mesh _ hℓ) _
  by_contra! hbad
  obtain ⟨n,hn,hh⟩ := exists_seq_forall_of_frequently hbad
  have ht := (tendsto_time s₀ hℓ).comp (hn.mono_right (show visit ν S p Q s₀ ℓ ≤ atTop
    from inf_le_left))
  obtain ⟨s,hs,_,hm,he,hg⟩ := Source.choose hη hb hB hβ hβ' hγ ht (fun i => (hh i).1)
  have hy := witness hν hS hp hℓ hβ hβ' hη hb hB hH hv hn hs (fun i => (hh i).1) hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg.and (hs.eventually_ge_atTop (t₀-q)))
  have hu := tendsto_add_atTop_nat N
  have hp' := h _ (hs.comp hu) (fun i => he (i+N))
    (fun i => (hN _ (Nat.le_add_left N i)).1) (hy.1.comp hu) q
  obtain ⟨i,hi⟩ := hp'.exists
  exact (hh (i+N)).2.not_ge (same_shift hη hb hB hc
    (sub_le_iff_le_add.mp (hN _ (Nat.le_add_left N i)).2) (hm (i+N)) hi)

theorem Persistent.cost_shift
    (h : Persistent (law ν S (probeUnit ν S p) ∘ spacing) Q b t₀ η γ c) (q : ℝ) :
    ∀ᶠ n in visit ν S p Q s₀ ℓ, cost (exponential b t₀ η) β s₀ ℓ n ≤
      max (4/c) 4 * (exponential b t₀ η (time s₀ ℓ n + q) + error β (time s₀ ℓ n + q)) := by
  have ht := (tendsto_time s₀ hℓ).mono_left (show visit ν S p Q s₀ ℓ ≤ atTop from inf_le_left)
  have h₀ : 0 < |q|+1 := add_pos_of_nonneg_of_pos (abs_nonneg q) one_pos
  filter_upwards [h.shift hν hS hp hℓ hβ hβ' hη hb hB hH hv hγ hc q,
    ht.eventually (Source.error_window hβ hβ' _ h₀)] with n hn hu
  let t := time s₀ ℓ n
  let H := exponential b t₀ η
  change H t + error β t ≤ _
  have h₁ := error_pos β (t+q)
  have h₂ := hH.nonneg (t+q)
  have h₃ := add_nonneg h₂ h₁.le
  rcases le_total (error β t) (H t) with he | he
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) h₃)
    rw [div_mul_eq_mul_div,le_div_iff₀' hc]
    have h₄ : c * H t ≤ 2 * H (t+q) := hn he
    linarith only [h₄,h₁,mul_le_mul_of_nonneg_left he hc.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h₃)
  have h₄ : error β t ≤ 2 * error β (t+q) := by
    apply hu
    rw [show t + q - time s₀ ℓ n = q from add_sub_cancel_left _ _]
    exact le_add_of_nonneg_right zero_le_one
  linarith only [h₂,h₄,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
