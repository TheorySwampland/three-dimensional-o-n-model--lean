module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Iteration
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Iteration

/-! A common linear response for every admitted exterior. The
single-site and general packet updates have the same step size on
each row, even when the sampled state moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Collision Filter NonGaussian QFTInfra.Foundation
open Collision.Odd hiding ReadyAt PushAt
open Collision.Ring (Stack Gauge Zone)
open NonGaussian.Harmonic.Spatial (point)
open Length.Return (Path Control)
open Length.Return.Odd (ReadyAt PushAt CapacityAt)
open Stress.Fusion.Odd (Close ResponseTable packet factorAt)
open Stress.Fusion.Cluster (Entry)
open scoped Topology

open Stress.Fusion.Odd (mean_close mean_product)

structure Approximation (ν : Path) (z : UnitFn) (Γ : Gauge) (H T M R ζ h : ℝ)
    (d k : ℕ) (S : Stack) (δ : ℝ) (J : ResponseTable) : Prop where
  pos : 0 < δ
  one : ∀ {B : ℝ}, H ≤ B → ∀ᶠ n in Γ.net, ∀ {P N L},
    Entry (ν n) z Γ H R ζ h B d n P N L →
      ∀ p, ‖point n p‖ ≤ δ →
      |singleAt S (ν n) z n Γ B P N p - L * (1 - h) ^ k| ≤ error (remainder d T M + R) h k
  many : ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ δ → ∀ᶠ n in Γ.net, ∀ {P N L},
    Entry (ν n) z Γ H R ζ h B d n P N L →
      ∀ {p q : List Site}, Close n δ u p q → p.length = q.length + 1 →
      p.length + 1 + P.length ≤ d → q.length + 1 + N.length ≤ d →
      |packet S (ν n) z n Γ B P N u p q -
        (packet Stack.empty (ν n) z n Γ B P N u p q - L * J n u p q)| ≤
      error (remainder d T M + R) h k

variable {ν : Path} {z : UnitFn} {Γ : Gauge} {C M T η H ε R ζ h δ r : ℝ}
    {S : Stack} {d k : ℕ} {J : ResponseTable} {e : Point 2}

theorem Approximation.empty (hζ : 0 < ζ) (hh : 0 ≤ h) :
    Approximation ν z Γ H T M R ζ h d 0 Stack.empty ζ (fun _ _ _ _ => 0) where
  pos := hζ
  one := by
    intro B _
    filter_upwards with n P N L ht p hp
    simpa only [pow_zero, mul_one, error] using ht.2.2 p hp
  many := by
    intro B u _ _ _
    filter_upwards with n P N L ht p q _ _ _ _
    simpa only [mul_zero, sub_zero, sub_self, abs_zero, error] using hh

/-- Push the joint estimate through the next inner ring. -/
theorem Approximation.push (ha : Approximation ν z Γ H T M R ζ h d k S δ J)
    (hp : PushAt ν z Γ C M T η H ε S r h e) (hr : 2 * r ≤ δ) (hR : 0 ≤ R) :
    ∃ θ J', Approximation ν z Γ H T M R ζ h d (k + 1)
      (S.push r (Γ.shell 0 e r) (-h)) θ J' := by
  have hK := remainder_nonneg d hp.old.nonneg M
  have h₀ := hp.new.centered.pos
  obtain ⟨ρ, hρ, hlink⟩ := Length.Return.Odd.link_close_at hp.old.control h₀ hp.pos
  let D := Γ.shell 0 e r
  let J' : ResponseTable := fun n u p q => J n u p q +
    h * mean D n (factorAt (ν n) z n Γ u p q) * (1 - h) ^ k
  let θ := min ρ (r / 16)
  have hθ : θ ≤ r / 16 := min_le_right _ _
  have hθr : θ ≤ r := by linarith only [hθ, h₀]
  have hθδ : θ ≤ δ := by linarith only [hθ, h₀, hr]
  refine ⟨θ, J', lt_min hρ (by positivity), ?_, ?_⟩
  · intro B hB
    filter_upwards [ha.one hB, hp.advance_single d hB, hp.between, hlink] with
      n hs hstep hw hl P N L ht p hq
    have hi : Inside n r p := by unfold Inside; linarith only [hq, hθ, h₀]
    refine single_step hp.pos.le hp.small hR hK (hstep ht.1 hi)
      (hs ht p (hq.trans hθδ)) (mean_close fun w hmem => ?_)
    have h' := hw w hmem
    exact single_product hp.pos.le hp.small ht.2.1
      (hl p w (hq.trans (min_le_left _ _)) h') (hs ht w (h'.upper.trans hr))
  · intro B u hB hu hδ
    filter_upwards [ha.one hB, ha.many hB hu (hδ.trans hθδ), advance hp d hB hu,
      hp.between, factor_bound hp.old.control h₀ hp.comparable hu]
      with n hs ht hstep hw hf P N L hsrc p q hi hc h₁ h₂
    have hi' := hi.mono hθr
    refine triple_step hp.pos.le hp.small hR hK (hstep hsrc.1 hi' hc h₁ h₂) (ht hsrc (hi.mono hθδ) hc h₁ h₂)
      (mean_product (D := D) (F := factorAt (ν n) z n Γ u p q) ?_ ?_)
    · exact fun w hmem => hf hi' (hw w hmem) hc
    exact fun w hmem => hs hsrc w ((hw w hmem).upper.trans hr)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
