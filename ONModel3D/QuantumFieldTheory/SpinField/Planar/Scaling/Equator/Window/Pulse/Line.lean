module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line.Placement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The lower bound for a straight strip from two finite packings.
Depth is fixed by the first packing. The aspect ratio for the second
packing is fixed before the exterior error constant and the scale. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line

open Filter

variable {Q : ℝ → ℝ → ℝ → Prop} {G : ℝ → ℝ} {a : Rail.Ledger G} {C ρ z β : ℝ}

/-- A row measures the information of each prefix with the two
exteriors. In their chain rules the information R with the earlier
probes is common. U and V are the corresponding single-probe readings
with earlier outputs retained. The exterior estimate may depend on
both the depth and the fixed aspect ratio. -/
def Detector (Q : ℝ → ℝ → ℝ → Prop) (a : Rail.Ledger G) (ρ : ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ K : ℝ, 0 < K → ∃ C : ℝ, ∀ᶠ d : ℝ in atTop,
    ∀ v : ℝ, Q D (K * d) v → ∀ L : ℝ, ∀ u : Rail.Pair L, u ≤ Rail.flat u.val.length →
    ∀ n : ℕ, 0 < n → ∀ x : ℕ → ℝ, Placement u D (K * d) d n x →
    ∃ F H U V R : ℕ → ℝ, F 0 = 0 ∧ H 0 = 0 ∧
      F n - H n ≤ a.cost u (Rail.flat u.val.length) ∧
      ∀ i < n, F (i + 1) + R i = F i + U i ∧ H (i + 1) + R i = H i + V i ∧
        v ≤ U i ∧ V i ≤ C * d ^ ρ

private theorem ratio (hz : 0 ≤ z) (hβ : 0 < β) {D : ℝ} (hD : 0 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℝ, 1 ≤ d → z * gap D d ≤ β * (K * d) := by
  let K := (z * (4 * (3 * D + 1)) + 1) / β
  refine ⟨K, by unfold K; positivity, fun d hd => ?_⟩
  have he : β * K = z * (4 * (3 * D + 1)) + 1 := mul_div_cancel₀ _ hβ.ne'
  rw [← mul_assoc, he]
  linarith only [mul_le_mul_of_nonneg_left (gap_le hD hd) hz, hd]

/-- The common earlier readings cancel without a bound on their
size or on the separate prefix information. -/
theorem joint {v R : ℝ} {n : ℕ} {F H U V S : ℕ → ℝ} (hf : F 0 = 0) (hh : H 0 = 0)
    (hm : ∀ i < n, F (i + 1) + S i = F i + U i ∧ H (i + 1) + S i = H i + V i ∧
      v ≤ U i ∧ V i ≤ R) :
    n * (v - R) ≤ F n - H n := by
  refine row (a := fun i => F i - H i) (by rw [hf, hh, sub_self]) ?_
  intro i hi
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hm i hi
  linarith only [h₁, h₂, h₃, h₄]

theorem Detector.line (h : Detector Q a ρ) (hρ : ρ < 1) (hc : Copies Q C ρ)
    (hr : (z : EReal) ≤ limsup (rate Q) atTop) : a.Line z := by
  intro δ hδ
  rcases le_total z 0 with hz | hz
  · refine ⟨1, 1, 0, one_pos, one_pos, fun L hL i hi _ =>
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hz, hδ]) hL).trans (a.nonneg hi)⟩
  let β := δ / 7
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨D, hD, hv⟩ := rectangle hz hr hc hρ hβ
  have hD' := zero_lt_one.trans_le hD
  obtain ⟨K, hK, hg⟩ := ratio hz hβ hD'
  obtain ⟨B, ht⟩ := h D hD K hK
  have hw : Tendsto (fun d : ℝ => K * d) atTop atTop := tendsto_id.const_mul_atTop hK
  obtain ⟨d, hd, ht', ⟨v, hv', hv''⟩, hb⟩ :=
    ((eventually_ge_atTop 1).and (ht.and ((hw.eventually hv).and
      (power_loss hρ (mul_pos hβ hK) B)))).exists
  have hd' := zero_lt_one.trans_le hd
  have hW := mul_pos hK hd'
  have hv₀ : (z - 5 * β) * (K * d) ≤ v - B * d ^ ρ := by
    linarith only [hv'', hb]
  have hp := pack hz hβ (by positivity : 0 ≤ 5 * β) hW (gap_pos hD' hd').le
    (margin_pos hD' hd').le (hg d hd) hv₀
  obtain ⟨L₀, hl⟩ := eventually_atTop.mp hp
  refine ⟨1, depth d, L₀, one_pos, depth_pos hd', ?_⟩
  intro L hL u hu hu'
  obtain ⟨n, hn, hfit, hrow⟩ := hl L hL
  obtain ⟨F, H, U, V, S, hf, hh, hs, hm⟩ := ht' v hv' L u hu n hn _
    (placement hD' hW hd' hu hu' hfit)
  have he : z - δ = z - 5 * β - 2 * β := by unfold β; ring
  rw [he]
  exact hrow.trans ((joint hf hh hm).trans hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line
