module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Shell.Valid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Front
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Smooth

/-! The two negative legs retain separate length scales. The one at
the distant point costs the rate at one. The nearby leg uses the
shell radius. This gives a uniform quadratic remainder for each choice
of the four replica labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open Filter QFTInfra.Foundation Replica
open NonGaussian.Harmonic.Spatial (point)
open Collision.Ring (Stack factor)
open Cloud (Stage fine spot smooth_spot mesh_limit)

variable {ν : State} {z : UnitFn} {y v : Point 2} {Γ : Ring.Gauge} {Δ u α C M t : ℝ}

private theorem front (hS : Setting y v u α) (Γ : Ring.Gauge) (t : ℝ) {n : ℕ} {p q v' y' : Site}
    (hp : dist (point n p) 0 < u/8) (hq : dist (point n q) 0 < u/8)
    (hv : dist (point n v') v < α*u/8) (hy : dist (point n y') y < 1/8)
    (b c d e : Bool) :
    let S := Stack.empty.push (α*u) (patchAt Γ v u α) (-t)
    Ring.Front n S.radius S.zone (Odd.level n 1 1 (α*u)) [(b,p),(c,q)] [(d,v'),(e,y')] ∧
      Ring.massAt Γ (Odd.level n 1 1 (α*u)) [(b,p),(c,q)] [(d,v'),(e,y')] =
        32^4 * Γ.rate (α*u) * Γ.rate 1 := by
  have hr : α*u ≤ u := mul_le_of_le_one_left hS.pos.le (hS.thin.trans (by norm_num))
  have hvn := abs_norm_sub_norm_le (point n v') v
  rw [← dist_eq_norm, hS.size, abs_le] at hvn
  have hyn := abs_norm_sub_norm_le (point n y') y
  rw [← dist_eq_norm, hS.unit, abs_le] at hyn
  have hv' : Odd.level n 1 1 (α*u) v' = α*u :=
    ite_eq_right (by linarith only [hvn.2, hv, hr, hS.small])
  have hy' : Odd.level n 1 1 (α*u) y' = 1 :=
    ite_eq_left (by linarith only [hyn.1, hy])
  have hleft (i : Bool × Site) (hi : i ∈ [(b,p),(c,q)]) : ‖point n i.2‖ < u/8 := by
    rw [dist_zero_right] at hp hq
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hp
    rw [List.mem_singleton.mp hi]
    exact hq
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    refine Fin.cases ?_ (fun j => Fin.elim0 j)
    intro w hw
    change α*u/4 ≤ dist (point n i.2) w
    rw [dist_comm, dist_eq_norm]
    linarith only [hr, hleft i hi, (hS.norm_w_at hw).1, norm_sub_norm_le w (point n i.2), hS.pos]
  · intro i hi
    refine Fin.cases ?_ (fun j => Fin.elim0 j)
    intro w hw
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [hv']
      linarith only [hv, (hS.dist_v_at hw).1, dist_triangle_left v w (point n v'), hS.mul_pos]
    rw [List.mem_singleton.mp hi, hy']
    linarith only [hy, (hS.dist_y_at hw).1, dist_triangle_left w y (point n y')]
  · intro i hi j hj _
    rw [dist_comm, dist_eq_norm]
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [hv']
      linarith only [hr, hleft i hi, hvn.1, hv, norm_sub_norm_le (point n v') (point n i.2),
        hS.pos]
    rw [List.mem_singleton.mp hj, hy']
    linarith only [hS.small, hleft i hi, hyn.1, hy, norm_sub_norm_le (point n y') (point n i.2)]
  · simp [Ring.massAt, hv', hy', mul_assoc]

theorem Setting.step_at (hS : Setting y v u α) (h : Ring.Control ν z Γ)
    (hC : 256 ≤ C) (hr : Γ.Comparable (α*u) C) (hc : Ring.CapacityAt ν z Γ C M)
    (ht : 0 < t) (hsmall : M*t ≤ 1/8) {L : Filter Stage}
    (hl : L ≤ fine) (hn : Tendsto Prod.snd L Γ.net) :
    ∀ᶠ a : Stage in L, ∀ p ∈ (spot 0 a).support, ∀ q ∈ (spot 0 a).support,
      ∀ v' ∈ (spot v a).support, ∀ y' ∈ (spot y a).support, ∀ b c d e : Bool,
      |(Stack.empty.push (α*u) (patchAt Γ v u α) (-t)).read ν z a.2 [(b,p),(c,q)] [(d,v'),(e,y')] -
        (Stack.empty.read ν z a.2 [(b,p),(c,q)] [(d,v'),(e,y')] +
          -t * (patchAt Γ v u α).sum a.2
            (Stack.empty.mark ν z a.2 [(b,p),(c,q)] [(d,v'),(e,y')]))| ≤
        Layer.penalty 2 1 * (M*t)^2 * (32^4 * Γ.rate (α*u) * Γ.rate 1) := by
  have hR : ∀ r ∈ ({1, α*u} : Finset ℝ), 0 < r := by
    simp [hS.mul_pos]
  have he := (hS.valid_at h hC hr hc.1 ht hsmall).step h hc hR
  filter_upwards [hn.eventually he,
    ((smooth_spot 0).located (u/8) (div_pos hS.pos (by norm_num))).filter_mono hl,
    ((smooth_spot v).located (α*u/8) (div_pos hS.mul_pos (by norm_num))).filter_mono hl,
    ((smooth_spot y).located (1/8) (by norm_num)).filter_mono hl]
      with a ha h₀ hv hy p hp q hq v' hv' y' hy' b c d e
  obtain ⟨hf,hm⟩ := front hS Γ t (h₀ p hp) (h₀ q hq) (hv v' hv') (hy y' hy') b c d e
  have hh := ha (d := 2) (Odd.level_range a.2 1 1 (α*u)) hf le_rfl le_rfl
  rwa [hm, abs_neg, abs_of_pos ht] at hh

theorem Setting.step (hS : Setting y v u α) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Ring.Capacity ν z Δ 256 M)
    (ht : 0 < t) (hsmall : M*t ≤ 1/8) :
    ∀ᶠ a : Stage in fine, ∀ p ∈ (spot 0 a).support, ∀ q ∈ (spot 0 a).support,
      ∀ v' ∈ (spot v a).support, ∀ y' ∈ (spot y a).support, ∀ b c d e : Bool,
      |(Stack.empty.push (α*u) (patch Δ v u α) (-t)).read ν z a.2 [(b,p),(c,q)] [(d,v'),(e,y')] -
        (Stack.empty.read ν z a.2 [(b,p),(c,q)] [(d,v'),(e,y')] +
          -t * (patch Δ v u α).sum a.2
            (Stack.empty.mark ν z a.2 [(b,p),(c,q)] [(d,v'),(e,y')]))| ≤
        Layer.penalty 2 1 * (M*t)^2 * (32^4 * factor Δ (α*u)) := by
  have hone : (Ring.homogeneous Δ).rate 1 = 1 := Real.one_rpow _
  simpa only [hone,mul_one] using! hS.step_at (h.control hg) le_rfl
    (Ring.Gauge.Comparable.mono (h.comparable hS.mul_pos) (by norm_num)) hc.general ht hsmall le_rfl Cloud.mesh_limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
