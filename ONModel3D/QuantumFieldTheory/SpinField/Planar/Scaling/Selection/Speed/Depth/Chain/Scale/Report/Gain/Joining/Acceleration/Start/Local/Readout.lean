module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Deviation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Correspondence

/-! The weights on an arbitrary analytic direction have the exact
ordinary vacuum value at the base. Away from the base the discrepancy
is an analytic multiple of the period displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Coefficients (Values)
open Filter
open scoped Topology

variable {G : Frame κ} {c : ℝ} {η μ θ : Wide} {o : F.Tables} {q : G.Tables}
    {V W : Flow.Family → ℝ} {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {R : ℕ} {P : Tuning κ}
    (s : F.Solvable ι P R o V) (h : Slot.Room F u θ (F.ratio.val^3))
    (p : Slot.Placement F u) (S : (ι → ℝ) →L[ℝ] κ → ℝ)

variable (G₁ : Frame κ) (q₁ : G₁.Tables) (c₁ : ℝ)
    (x₁ : ℝ → Table.Map F.Tone) (y₁ : ℝ → Table.Map G₁.Tone)
    (v : ℝ → Fin R → ℝ)

structure PeriodReadout (f : ℝ → Values G₁) : Prop where
  analytic : AnalyticAt ℝ f 0
  arm : ∀ t i, (f t).1 i = ∑ j, lifted (θ := θ) s S x₁ v t j * G₁.ends.right j i
  sum : ∀ t, HasSum (fun n : ℕ => (c₁⁻¹)^n * vacuumTerm G₁ (lifted (θ := θ) s S x₁ v t)
    (value G₁.cost G₁.period_pos (G₁.put q₁ θ.width (y₁ t)) θ.width) n) (f t).2
  multiplier : AnalyticAt ℝ (vacuumCorrection s h p S ∘ x₁) 0
  base : (f 0).2 =
    Slot.pairing h.fit.one h.upper θ Flow.vacant o (x₁ 0)
      (Joint.Change.localColumn s h p S (x₁ 0) (v 0))
  residual : ∀ᶠ t in 𝓝 (0:ℝ),
    Slot.pairing h.fit.one h.upper θ Flow.vacant o (x₁ t)
      (Joint.Change.localColumn s h p S (x₁ t) (v t)) =
    (f t).2 + vacuumCorrection s h p S (x₁ t) (Joint.Change.power s θ (x₁ t) (v t) - v t)

variable {G₁ q₁ c₁ x₁ y₁ s h p S v} {f : ℝ → Values G₁}

theorem PeriodReadout.bound (r₀ : PeriodReadout s h p S G₁ q₁ c₁ x₁ y₁ v f) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ),
      ‖Slot.pairing h.fit.one h.upper θ Flow.vacant o (x₁ t)
          (Joint.Change.localColumn s h p S (x₁ t) (v t)) - (f t).2‖ ≤
        C * ‖Joint.Change.power s θ (x₁ t) (v t) - v t‖ := by
  let K := vacuumCorrection s h p S ∘ x₁
  refine ⟨‖K 0‖ + 1,add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos,?_⟩
  filter_upwards [r₀.residual,r₀.multiplier.continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one ‖K 0‖))] with t ht hb
  rw [ht,add_sub_cancel_left]
  exact ((K t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_of_lt hb) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
