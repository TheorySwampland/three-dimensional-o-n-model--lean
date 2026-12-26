module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Push

/-! Projection of the three-leg word onto the one-leg reading. The
coefficient is common to all exteriors up to the fixed length bound.
Its construction uses only the three inner positions, the mesh and
the stack, and is independent of the remote radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter NonGaussian QFTInfra.Foundation
open Collision.Ring (Stack factor shell Capacity)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ M T η H R ζ h : ℝ}

variable {Γ : Ring.Gauge}

theorem iterate_at (hr : Ring.Control ν z Γ)
    (hc : Ring.CapacityAt ν z Γ 256 M) (d : ℕ) (hT : 0 ≤ T) (hη : 0 < η)
    (ht : η*T*Real.exp (8*T) ≤ 1/4) (hH : 0 < H) (hR : 0 ≤ R) (hζ : 0 < ζ)
    (hh : 0 < h) (hu : h ≤ 1) (hm : M*h ≤ 1/8) (k : ℕ) (hk : (k:ℝ)*(M*h) ≤ T) :
    ∃ (S : Stack) (ε δ : ℝ) (J : Coefficient),
      ReadyAt ν z Γ 256 M T η H ε S ∧ S.total M = (k:ℝ)*(M*h) ∧
      ApproxAt ν z Γ H T M R ζ h d k S δ J := by
  induction k with
  | zero =>
    exact ⟨Stack.empty,H/16,ζ,_,ReadyAt.empty hr hc hT hη.le ht hH,
      by simp [Stack.empty_total], ApproxAt.empty hζ hh.le⟩
  | succ k ih =>
    have hb : M*h + (k:ℝ)*(M*h) ≤ T := by
      simpa only [Nat.cast_succ,add_mul,one_mul,add_comm (M*h)] using hk
    obtain ⟨S,ε,δ,J,hs,he,ha⟩ := ih (le_trans
      (le_add_of_nonneg_left (mul_pos hc.1 hh).le) hb)
    obtain ⟨u,hu',hδ,hc',hε,ho,hratio⟩ :=
      record_radius hr hs.centered.pos (lt_min hη hh) (half_pos ha.pos)
    have ho' : Γ.rate ε ≤ η * Γ.rate u :=
      ho.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Γ.pos hu').le)
    have he' : ‖(1 : Point 2)‖ = 1 := norm_one
    have hcost : M * |-h| + S.total M ≤ T := by rw [abs_neg,abs_of_pos hh,he]; exact hb
    have hnew := hs.push le_rfl he' hu' hε ho'
      (by rw [abs_neg,abs_of_pos hh]; exact hm) hcost hc'
    have hp : PushAt ν z Γ 256 M T η H ε S u h 1 :=
      ⟨hs,hnew,he',hh,hu,hε,hratio.trans (min_le_right ..),hc'⟩
    obtain ⟨θ,J',ha'⟩ := ha.push hp (by linarith only [hδ]) hR
    exact ⟨_,_,θ,J',hnew,by rw [Stack.push_total,abs_neg,abs_of_pos hh,he,Nat.cast_succ]; ring,ha'⟩

theorem project_at (hr : Ring.Control ν z Γ)
    (d : ℕ) (hH : 0 < H) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ ζ : ℝ, 0 < ζ → ∃ (ρ : ℝ) (J : Coefficient), 0 < ρ ∧
      ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ ρ →
      ∀ᶠ n : ℕ in Γ.net, ∀ {P N L}, SourceAt ν z Γ H R ζ h B d n P N L →
      ∀ {p q v}, Near n u p q v →
        |averageTripleAt Stack.empty ν z n Γ B P N u p q v - L * J n u p q v| ≤ ε := by
  obtain ⟨M,hc⟩ := Ring.exists_capacity_at hr 256 (by norm_num)
  obtain ⟨T,h,k,hT,hh,hu,hm,hk,hsmall⟩ := exists_steps d hc.1 hR hε
  obtain ⟨η,hη,ht⟩ := leak_exists T hT.le
  refine ⟨h,hh,fun ζ hζ => ?_⟩
  obtain ⟨S,σ,δ,J,hs,_,ha⟩ := iterate_at hr hc d hT.le hη ht hH hR.le hζ hh hu hm k hk
  obtain ⟨ρ,hρ,hf⟩ := ha.finish hs hh hu
  refine ⟨ρ,J,hρ,fun {B u} hB h₀ hd => ?_⟩
  filter_upwards [hf hB h₀ hd] with n hn P N L hsrc p q v hv
  exact (hn hsrc hv).trans hsmall

theorem iterate (hr : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hc : Capacity ν z Δ 256 M) (d : ℕ) (hT : 0 ≤ T) (hη : 0 < η)
    (ht : η*T*Real.exp (8*T) ≤ 1/4) (hH : 0 < H) (hR : 0 ≤ R) (hζ : 0 < ζ)
    (hh : 0 < h) (hu : h ≤ 1) (hm : M*h ≤ 1/8) (k : ℕ) (hk : (k:ℝ)*(M*h) ≤ T) :
    ∃ (S : Stack) (ε δ : ℝ) (J : Coefficient),
      Ready ν z Δ 256 M T η H ε S ∧ S.total M = (k:ℝ)*(M*h) ∧
      Approx ν z Δ H T M R ζ h d k S δ J := by
  obtain ⟨S,ε,δ,J,hs,he,ha⟩ :=
    iterate_at (hr.control hg) hc.general d hT hη ht hH hR hζ hh hu hm k hk
  exact ⟨S,ε,δ,J,hs.original hr hg,he,ha.original⟩

theorem project (hr : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (d : ℕ) (hH : 0 < H) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ ζ : ℝ, 0 < ζ → ∃ (ρ : ℝ) (J : Coefficient), 0 < ρ ∧
      ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ ρ →
      ∀ᶠ n : ℕ in atTop, ∀ {P N L}, Source ν z Δ H R ζ h B d n P N L →
      ∀ {p q v}, Near n u p q v →
        |averageTriple Stack.empty ν z n Δ B P N u p q v - L * J n u p q v| ≤ ε :=
  project_at (hr.control hg) d hH hR hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
