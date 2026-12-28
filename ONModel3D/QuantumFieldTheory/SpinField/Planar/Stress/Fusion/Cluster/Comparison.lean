module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Error.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Finish

/-!
# A shared projection coefficient for ordinary point exteriors

The first comparison asks for the single charge near zero. The second
tracks the three charges in a smaller box. Its coefficient depends on
their locations and separation scale, but not on the exterior word.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology


/-- The unaveraged one-leg input in a fixed physical neighborhood. -/
def Entry (ν : State) (z : UnitFn) (Γ : Gauge) (H R ζ h B : ℝ) (d n : ℕ)
    (P N : List Site) (L : ℝ) : Prop :=
  Target n H B d P N ∧ |L| ≤ R ∧
    ∀ p, ‖point n p‖ ≤ ζ → |singleAt Stack.empty ν z n Γ B P N p - L| ≤ h

/-- Both estimates use the same shells. -/
structure Comparison (ν : State) (z : UnitFn) (Γ : Gauge) (H T M R ζ h : ℝ)
    (d k : ℕ) (S : Stack) (δ : ℝ) (J : Coefficient) : Prop where
  pos : 0 < δ
  one : ∀ {B : ℝ}, H ≤ B → ∀ᶠ n in Γ.net, ∀ {P N L},
    Entry ν z Γ H R ζ h B d n P N L →
      ∀ p, ‖point n p‖ ≤ δ →
      |singleAt S ν z n Γ B P N p - L * (1 - h) ^ k| ≤ error (remainder d T M + R) h k
  three : ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ δ → ∀ᶠ n in Γ.net, ∀ {P N L},
    Entry ν z Γ H R ζ h B d n P N L →
      ∀ {p q v}, Inner n δ u p q v →
      |tripleAt S ν z n Γ B P N u p q v -
        (tripleAt Stack.empty ν z n Γ B P N u p q v - L * J n u p q v)| ≤
      error (remainder d T M + R) h k

variable {ν : State} {z : UnitFn} {Γ : Gauge} {C M T η H ε R ζ h δ r : ℝ}
    {S : Stack} {d k : ℕ} {J : Coefficient} {e : Point 2}

theorem Comparison.empty (hζ : 0 < ζ) (hh : 0 ≤ h) :
    Comparison ν z Γ H T M R ζ h d 0 Stack.empty ζ (fun _ _ _ _ _ => 0) where
  pos := hζ
  one := by
    intro B _
    filter_upwards with n P N L ht p hp
    simpa only [pow_zero, mul_one, error] using ht.2.2 p hp
  three := by
    intro B u _ _ _
    filter_upwards with n P N L ht p q v hi
    simpa only [mul_zero, sub_zero, sub_self, abs_zero, error] using hh

private theorem mean_close {n : ℕ} {D : Zone} {F : Site → ℝ} {L E : ℝ}
    (hb : ∀ w ∈ D.sites n, |F w - L| ≤ E) : |mean D n F - L| ≤ E := by
  have hi := Ring.abs_avg_le_of_forall (n := n) (x := D.center) (r := D.width)
    (F := fun w => F w - L) hb
  rwa [Ring.avg_sub, Ring.avg_const] at hi

private theorem mean_product {n : ℕ} {D : Zone} {F G : Site → ℝ} {L E : ℝ}
    (hf : ∀ w ∈ D.sites n, |F w| ≤ 2097152)
    (hg : ∀ w ∈ D.sites n, |G w - L| ≤ E) :
    |mean D n (fun w => F w * G w) - mean D n F * L| ≤ 2097152 * E := by
  unfold mean
  rw [← Ring.avg_mul, ← Ring.avg_sub]
  refine Ring.abs_avg_le_of_forall fun w hw => ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul (hf w hw) (hg w hw) (abs_nonneg _) (by norm_num)

/-- Push the joint estimate through the next inner ring. -/
theorem Comparison.push (ha : Comparison ν z Γ H T M R ζ h d k S δ J)
    (hp : PushAt ν z Γ C M T η H ε S r h e) (hr : 2 * r ≤ δ) (hR : 0 ≤ R) :
    ∃ θ J', Comparison ν z Γ H T M R ζ h d (k + 1)
      (S.push r (Γ.shell 0 e r) (-h)) θ J' := by
  have hK := remainder_nonneg d hp.old.nonneg M
  have h₀ := hp.new.centered.pos
  obtain ⟨ρ, hρ, hlink⟩ := link_close_at hp.old.control h₀ hp.pos
  let D := Γ.shell 0 e r
  let J' : Coefficient := fun n u p q v => J n u p q v +
    h * mean D n (fourAt ν z n Γ u p q v) * (1 - h) ^ k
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
    filter_upwards [ha.one hB, ha.three hB hu (hδ.trans hθδ), advance hp d hB hu,
      hp.between, four_bound hp.old.control h₀ hp.comparable hu]
      with n hs ht hstep hw hf P N L hsrc p q v hi
    have hi' := hi.mono hθr
    refine triple_step hp.pos.le hp.small hR hK (hstep hsrc.1 hi') (ht hsrc (hi.mono hθδ))
      (mean_product (D := D) (F := fourAt ν z n Γ u p q v) ?_ ?_)
    · exact fun w hmem => hf p q v w hi' (hw w hmem)
    exact fun w hmem => hs hsrc w ((hw w hmem).upper.trans hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster
end
