module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Tail.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniformly for all later bounded approximations, one leg can be replaced
by a fixed smooth field window of any prescribed accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open MeasureTheory Filter
open Meet.Marker (Second)
open Meet.Calibration (second_of_norm square_eq pairing enlarge)
open scoped Classical Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h q u : Ω → ℝ}
    {a b c C T : ℝ} {k : ℕ}

variable {σ ε b' e : ℝ} {F Q U G : ℕ → Ω → ℝ}

def Replaces (μ : Measure Ω) (h : Ω → ℝ) (Q F G : ℕ → Ω → ℝ) : Prop :=
  ∀ (N : ℕ) {ε : ℝ}, 0 < ε → ∃ m ≥ N, ∀ n ≥ m,
    |(∫ ω, h ω * (Q n ω * G n ω) ∂μ) - ∫ ω, h ω * (F m ω * G n ω) ∂μ| ≤ ε

theorem replace (hh : Powers μ h) (hF : ∀ m, Powers μ (F m))
    (hQ : ∀ n, MemLp (Q n) 2 μ) (hU : ∀ m, MemLp (U m) 2 μ)
    (hG : ∀ n, Second μ (G n) b) (hV : ∀ n, Second μ (Q n * G n) b')
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (he : 0 ≤ e) (hσ : 0 < σ)
    (hd : ∀ m n, m ≤ n → Second μ (Q n-U m) (e*(zoom m).val^σ))
    (hc : ∀ k : ℕ, ∃ c ≥ (0:ℝ), ∀ m,
      Second μ (h^k * F m) (((m:ℝ)+1)*c))
    (hp : ∀ m n T, 0 < T → (∫ ω, U m ω * (keep T h*G n) ω ∂μ) =
      ∫ ω, F m ω * (keep T h*G n) ω ∂μ) :
    Replaces μ h Q F G := by
  intro N ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(σ/2))
  have hk' : 1 ≤ (σ/2)*(k:ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (half_pos hσ)).mp hk).le
  obtain ⟨c,hc₀,hc⟩ := hc (k+1+1)
  let a := ‖(hh.2 (k+1+1)).toLp _‖
  have ha : 0 ≤ a := norm_nonneg _
  have ht := (rate_zero hσ).mul_const (a*b'+e*b+c*b)
  rw [zero_mul] at ht
  obtain ⟨m,hm,hsmall⟩ := ((eventually_ge_atTop N).and (ht.eventually_le_const hε)).exists
  refine ⟨m,hm,fun n hn => ?_⟩
  have hv := zoom_pos m
  exact (switch hh.1 (hF m) (hQ n) (hU m) (hG n) (hV n)
    (second_self (hh.2 (k+1+1))) (hc m) (hd m n hn) ha hb (by positivity) hb'
    (inv_pos.mpr (rate_pos σ m)) (by positivity) (hp m n _ (inv_pos.mpr (rate_pos σ m)))).trans
      ((price_small ha hb hc₀ hb' hk' m e).trans hsmall)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
