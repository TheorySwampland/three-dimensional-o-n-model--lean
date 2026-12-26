module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Link.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Error.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Finish

/-! Apply one negative shell to the two comparisons. The coefficient
for the three inner legs records their actual first reading, without
using a limiting far-leg formula. It is common to all exterior words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter NonGaussian QFTInfra.Foundation
open Collision.Ring (Stack Zone shell)
open Harmonic.Spatial (point)

variable {ν : State} {z : UnitFn} {Δ C M T η H ε R ζ h δ r : ℝ} {S : Stack}
    {d k : ℕ} {J : Coefficient} {e : Point 2}

private theorem mean_close {n : ℕ} {D : Zone} {F : Site → ℝ} {L E : ℝ}
    (hb : ∀ w ∈ D.sites n, |F w - L| ≤ E) : |mean D n F - L| ≤ E := by
  have hi := Ring.abs_avg_le_of_forall (n := n) (x := D.center) (r := D.width)
    (F := fun w => F w - L) hb
  rwa [Ring.avg_sub,Ring.avg_const] at hi

private theorem mean_product {n : ℕ} {D : Zone} {F G : Site → ℝ} {L E : ℝ}
    (hf : ∀ w ∈ D.sites n, |F w| ≤ 2097152)
    (hg : ∀ w ∈ D.sites n, |G w - L| ≤ E) :
    |mean D n (fun w => F w * G w) - mean D n F * L| ≤ 2097152 * E := by
  unfold mean
  rw [← Ring.avg_mul,← Ring.avg_sub]
  apply Ring.abs_avg_le_of_forall
  intro w hw
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (hf w hw) (hg w hw) (abs_nonneg _) (by norm_num)

variable {Γ : Ring.Gauge}

theorem ApproxAt.push (ha : ApproxAt ν z Γ H T M R ζ h d k S δ J)
    (hp : PushAt ν z Γ C M T η H ε S r h e) (hr : 2*r ≤ δ) (hR : 0 ≤ R) :
    ∃ (θ : ℝ) (J' : Coefficient), ApproxAt ν z Γ H T M R ζ h d (k+1)
      (S.push r (Γ.shell 0 e r) (-h)) θ J' := by
  have h₀ := hp.new.centered.pos
  have hK := remainder_nonneg d hp.old.nonneg M
  obtain ⟨ρ,hρ,hlink⟩ := link_close_at hp.old.control h₀ hp.pos
  let D := Γ.shell 0 e r
  let J' : Coefficient := fun n u p q v => J n u p q v +
    h * mean D n (fourAt ν z n Γ u p q v) * (1-h)^k
  refine ⟨min ρ (r/16), J', lt_min hρ (by positivity), ?_, ?_⟩
  · intro B hB
    filter_upwards [ha.single hB, hp.average_single d hB, hp.between, hlink] with
      n hs hstep hw hl P N L ht p hq
    have hq' := le_min_iff.mp hq
    apply single_step hp.pos.le hp.small hR hK (hstep ht.1 (by
      unfold Inside
      linarith only [hq'.2,h₀])) (hs ht p (by linarith only [hq'.2,h₀,hr]))
    refine mean_close fun w hmem => ?_
    have h' := hw w hmem
    exact single_product hp.pos.le hp.small ht.2.1 (hl p w hq'.1 h')
      (hs ht w (h'.upper.trans hr))
  · intro B u hB hu hδ
    have hur : 16*u ≤ r := by linarith only [(le_min_iff.mp hδ).2]
    have hud : u ≤ δ := by linarith only [hur,hr,hu]
    filter_upwards [ha.single hB,ha.triple hB hu hud,hp.average_triple d hB hu hur,hp.between,
      four_bound_at hp.old.control hp.comparable hu hur] with n hs ht hstep hw hf P N L hsrc p q v hv
    refine triple_step hp.pos.le hp.small hR hK (hstep hsrc.1 hv) (ht hsrc hv)
      (mean_product (D := D) (F := fourAt ν z n Γ u p q v) ?_ ?_)
    · exact fun w hmem => hf p q v w hv (hw w hmem)
    exact fun w hmem => hs hsrc w ((hw w hmem).upper.trans hr)

theorem Approx.push (ha : Approx ν z Δ H T M R ζ h d k S δ J)
    (hp : Push ν z Δ C M T η H ε S r h e) (hr : 2*r ≤ δ) (hR : 0 ≤ R) :
    ∃ (θ : ℝ) (J' : Coefficient), Approx ν z Δ H T M R ζ h d (k+1)
      (S.push r (shell Δ 0 e r) (-h)) θ J' := by
  obtain ⟨θ,J',h⟩ := ha.general.push hp.general hr hR
  exact ⟨θ,J',h.original⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
