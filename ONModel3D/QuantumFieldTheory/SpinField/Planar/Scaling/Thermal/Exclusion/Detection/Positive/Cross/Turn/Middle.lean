module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Invariant

/-! The distance from invariance under a quarter turn is a norm
of an actual signed wave. Its square at the middle of three equally
spaced planes is bounded by the product of its endpoint values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped InnerProductSpace Topology
open Wall (Observable)
open Mixing (spin spun transition transition_bound transition_pow transition_range
  transition_embed_pow)
open Cross.Plane (State heat)

def defect (v : Space) : ℝ := dist (spin v) v

def difference (X : Observable) := spun X + (-1:ℝ) • X

theorem error (p : ℕ) (X : Observable) :
    defect (wave p X) = ‖wave p (difference X)‖ := by
  rw [defect,dist_eq_norm,difference,Mixing.wave_add,Mixing.wave_smul,Mixing.wave_spun,
    neg_one_smul,sub_eq_add_neg]

variable {X : Observable} {p q : ℕ}

theorem lower (hx : DependsOn X (Stiffness.Markov.lower 2 1)) (hp : 1 ≤ p) :
    DependsOn (difference X) (Stiffness.Markov.lower 2 (p:ℤ)) := by
  have hv := hx.mono (show Stiffness.Markov.lower 2 1 ⊆ Stiffness.Markov.lower 2 (p:ℤ)
    from fun _ h => le_trans h (by exact_mod_cast hp : (1:ℤ) ≤ p))
  have hs : DependsOn (spun X) (Stiffness.Markov.lower 2 (p:ℤ)) := Mixing.rotate_depends hv
  intro σ τ he
  simp only [difference,ContinuousMap.add_apply,ContinuousMap.smul_apply,hs he,hv he]

theorem later (hx : DependsOn X (Stiffness.Markov.lower 2 1)) (hp : 1 ≤ p) (hq : p ≤ q) :
    defect (wave q X) ≤ defect (wave p X) := by
  rw [error,error,← Nat.add_sub_of_le hq,transition_pow (lower hx hp)]
  simpa only [map_zero,dist_zero_right] using
    Positive.heat_le transition_bound (wave p (difference X)) 0 (q-p)

theorem symmetric (k : ℕ) (x y : State) :
    ⟪(heat^k) x,y⟫_ℝ = ⟪x,(heat^k) y⟫_ℝ := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ']
    conv_rhs => rw [pow_succ]
    exact (Plane.symmetric _ _).trans (ih _ _)

theorem midpoint (x : State) (k : ℕ) :
    ‖(heat^k) x‖^2 ≤ ‖x‖ * ‖(heat^(k+k)) x‖ := by
  rw [← real_inner_self_eq_norm_sq,symmetric]
  exact (real_inner_le_norm ..).trans_eq (by rw [pow_add]; rfl)

theorem middle (hx : DependsOn X (Stiffness.Markov.lower 2 1)) (hp : 2 ≤ p) :
    defect (wave (2*p) X)^2 ≤ defect (wave p X) * defect (wave (3*p) X) := by
  have he : ∃ v : State, wave p (difference X) = Plane.embed v := by
    have hu := Mixing.transition_step (lower hx (p := p-1) (by omega))
    rw [Nat.sub_add_cancel (by omega)] at hu
    rw [hu]
    exact transition_range _
  obtain ⟨v,hv⟩ := he
  have hh := lower hx (show 1 ≤ p by omega)
  rw [error,error,error,show 2*p = p+p by omega,show 3*p = p+(p+p) by omega,
    transition_pow hh,transition_pow hh,hv,transition_embed_pow,transition_embed_pow,
    Plane.embed.norm_map,Plane.embed.norm_map,Plane.embed.norm_map]
  exact midpoint ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
