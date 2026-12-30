module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane.Decay

/-! The transition acts symmetrically on the plane. Thus vanishing
after a fixed number of time doublings implies vanishing at the
original positive separation for any uniformly bounded array. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat

open Filter MeasureTheory StatisticalMechanics
open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Frame Space)
open Detection.Positive.Cross.Plane (State embed heat evolve)
open Detection.Mixing (Approximable Projection Advances transition transition_bound
  transition_embed_pow)
open scoped Topology InnerProductSpace

variable {ι : Type*} {P : Fiber} {l : Filter ι} {U : Ultrafilter ι}
  {p q r n : ι → ℕ} {C : Frame P l} {V X Y : ι → Space} {B : ℝ} {x y : P.E}

open Detection.Positive.Cross.Plane (initial step_left step_right step_norm add symmetric)

theorem symmetry (m : ℕ) (a b : State) : ⟪evolve m a,b⟫_ℝ = ⟪a,evolve m b⟫_ℝ := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
    rw [step_left,step_right m b]
    exact (show ⟪heat (evolve m a),b⟫_ℝ = _ from symmetric _ _).trans (ih _ _)

theorem norm_mono {k m : ℕ} (h : k ≤ m) (a : State) : ‖evolve m a‖ ≤ ‖evolve k a‖ := by
  exact (antitone_nat_of_succ_le (f := fun i => ‖evolve i a‖)
    fun i => by rw [step_left]; exact step_norm _) h

theorem power_pair {v w : Space} (h : ∃ a, v = embed a) (g : ∃ b, w = embed b)
    (m : ℕ) : ⟪(transition^m) v,w⟫_ℝ = ⟪v,(transition^m) w⟫_ℝ := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  rw [transition_embed_pow,transition_embed_pow,LinearIsometry.inner_map_map,
    LinearIsometry.inner_map_map]
  exact symmetry m _ _

theorem half_bound {v : Space} (h : ∃ a, v = embed a) (m : ℕ) :
    ‖(transition^m) v‖ ^ 2 ≤ ‖v‖ * ‖(transition^(2*m)) v‖ := by
  obtain ⟨a,rfl⟩ := h
  rw [transition_embed_pow,transition_embed_pow,LinearIsometry.norm_map,
    LinearIsometry.norm_map,LinearIsometry.norm_map,← real_inner_self_eq_norm_sq,two_mul]
  change ⟪evolve m a,evolve m a⟫_ℝ ≤ ‖a‖ * ‖evolve (m+m) a‖
  rw [symmetry,add]
  exact real_inner_le_norm ..

theorem earlier (hv : ∀ᶠ i in l, ∃ a, V i = embed a)
    (hb : ∀ᶠ i in l, ‖V i‖ ≤ B) (k : ℕ)
    (hp : ∀ᶠ i in l, p i ≤ 2^k * q i)
    (hz : Tendsto (fun i => ‖(transition^(p i)) (V i)‖) l (𝓝 0)) :
    Tendsto (fun i => ‖(transition^(q i)) (V i)‖) l (𝓝 0) := by
  induction k generalizing q with
  | zero =>
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [hp,hv] with i hi hi'
    obtain ⟨a,ha⟩ := hi'
    rw [ha,transition_embed_pow,transition_embed_pow,LinearIsometry.norm_map,
      LinearIsometry.norm_map]
    exact norm_mono (by simpa using hi) _
  | succ k ih =>
    have hd : ∀ᶠ i in l, p i ≤ 2^k * (2 * q i) := by
      simpa only [pow_succ,mul_assoc] using hp
    have he := (ih hd).const_mul B
    rw [mul_zero] at he
    have hs : Tendsto (fun i => ‖(transition^(q i)) (V i)‖ ^ 2) l (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ he
      filter_upwards [hv,hb] with i hi hi'
      exact (half_bound hi _).trans (mul_le_mul_of_nonneg_right hi' (norm_nonneg _))
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat
end
