module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Prefix

/-! Continue the initial entries and each marked transfer identity using a finite set of real-axis germs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset Filter Metric
open Fair (SlotIndex append Valid degree payment)
open Acceleration.Register (Geometry size support)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (Reading packets mem_packets labels outside restore)
open Translation.Reversal (feeAt inserted)
open Translation.Reversal.Normalize (punctured)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output Choice assemble)
open scoped Classical Topology

variable {m j N : ℕ} {r u δ H C K s : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M₀ M W : Finset Site}
    {T : Finset (Finset Site)} {v : Marked} {b b₀ : Reading} {L : Finset SlotIndex}
    {J : Finset SlotIndex → ℂ → ℂ} {y : ℝ → Finset SlotIndex → ℂ}
    {x : ℝ → Reading} {a : ℂ → Reading}

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {ℓ : Filter ℝ} [ℓ.NeBot]

theorem sampled {p q : ℂ → ℂ} (hℓ : ℓ ≤ 𝓝[≠] 0) (hs : 0 < s)
    (hp : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ p z)
    (hq : ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ q z)
    (he : ∀ᶠ x : ℝ in ℓ, p x = q x) :
    Set.EqOn p q (ball (0:ℂ) s) :=
  AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hp hq
    (convex_ball (0:ℂ) s).isPreconnected (mem_ball_self hs)
    ((Acceleration.Order.real_tendsto.mono_left hℓ).frequently he.frequently)

theorem continue_exact (hℓ : ℓ ≤ 𝓝[≠] 0) (g : Geometry m H r u δ) (hs : 0 < s)
    (he : ∀ᶠ w : ℝ in ℓ, Exact m H U w N M₀ (x w) (y w))
    (hJ : ∀ L, Prefix m H U N M₀ L →
      DifferentiableOn ℂ (J L) (ball 0 s) ∧
      ∀ᶠ w : ℝ in ℓ, J L w = y w L)
    (hb : ∀ T ∈ packets H (outside H (U 1) M₀),
      (∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ (fun w => a w T) z) ∧
      ∀ᶠ w : ℝ in ℓ, a w T = x w T)
    (ht : t ∈ ball (0:ℂ) s) :
    Exact m H U t N M₀ (a t) (fun L => J L t) := by
  constructor
  · intro T hT
    obtain ⟨hL,hv⟩ := hJ _ (Route.start.finish (Nat.zero_le _) hT)
    obtain ⟨ha,hr⟩ := hb T hT
    refine sampled hℓ (p := J _) (q := fun z => z^degree ∅ * z^size T * a z T) hs
      (hL.analyticOnNhd isOpen_ball) (fun z hz => ?_) ?_ ht
    · exact ((analyticAt_id.pow _).mul (analyticAt_id.pow _)).mul (ha z hz)
    filter_upwards [he,hv,hr] with w hw h₁ h₂
    rw [h₁,h₂]
    exact hw.initial T hT
  intro j hj M L hh v hv ha T hT
  obtain ⟨h₁,h₂⟩ := hh.both hj g hv ha hT
  let R := fun c : Choice m H (labels H U (j+1)) T => append L j (v.1 ∪ assemble c)
  let f := fun z : ℂ => ∑ c, (Turn.Draw.cost c:ℂ) * J (R c) z
  have hf (z) (hz : z ∈ ball (0:ℂ) s) : AnalyticAt ℂ f z :=
    analyticAt_fun_sum _ fun c _ => analyticAt_const.mul
      ((hJ _ (h₂ c)).1.analyticOnNhd isOpen_ball z hz)
  simp only [Complex.real_smul]
  refine sampled hℓ (p := J _) (q := f) hs ((hJ _ h₁).1.analyticOnNhd isOpen_ball) hf ?_ ht
  filter_upwards [he,(hJ _ h₁).2,eventually_all.mpr (fun c => (hJ _ (h₂ c)).2)]
    with w hw h₃ h₄
  rw [h₃,hw.step j hj M L hh v hv ha T hT]
  exact sum_congr rfl fun c _ => by rw [Complex.real_smul,h₄ c]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
