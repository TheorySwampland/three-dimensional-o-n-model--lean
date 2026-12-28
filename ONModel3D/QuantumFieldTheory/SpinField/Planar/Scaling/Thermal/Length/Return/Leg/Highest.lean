module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Highest.Far

/-! A comparison to the distant source identifies the limiting slope. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision Filter QFTInfra.Foundation
open FirstZero.Orbit (Cycle unitReading)
open Pole (tip inward)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {q : Cycle} {d : ℕ}

variable {Γ : Ring.Gauge}

theorem highest_at (h : SelectedAt ν S z μ Γ q) {K : ℝ} (hK : 0 < K)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) :
    Tendsto (legAt q.main ν z Γ tip) (inward ⊓ approach Γ K) (𝓝 (2 * (1 - (d:ℝ)⁻¹))) := by
  cases d with
  | zero => omega
  | succ k =>
    let L := (inward ⊓ approach Γ K).curry q.far
    have hl : L ≤ cone q := fun _ hs => (mem_curry_iff.mp hs).filter_mono inf_le_left
    have ha : ∀ᶠ a in L, Admissible Γ K a.1 :=
      (tendsto_fst.mono_left curry_le_prod).eventually ((admissible Γ K).filter_mono inf_le_right)
    suffices ht : Tendsto (fun a : Point 2 × ℝ => legAt q.main ν z Γ tip a.1)
        L (𝓝 (2 * (1 - ((k+1:ℕ):ℝ)⁻¹))) by
      refine tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
      exact (eventually_curry_iff.mp (ht.eventually hs)).mono fun _ h => h.exists.choose_spec
    have hb := (hd.positive _ le_rfl).ne'
    have h₁ := (far_highest_at h hd hk).mono_left hl
    have h₂ := far_compare_at h hK (hl.trans (cone_le q)) ha k
    have hr := (h₁.sub h₂).div_const (unitReading μ (k+1))
    rw [sub_zero,mul_div_cancel_right₀ _ hb] at hr
    refine hr.congr fun a => ?_
    rw [sub_sub_cancel,mul_div_cancel_left₀ _ hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
