module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Drive.Germ
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! To transport the local slope estimate it suffices to
track the derivative along every convergent sequence. The
mean value points stay on a shrinking real segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive

open Filter Set
open QFTInfra.Foundation (Point)
open scoped Topology

variable {u : Ultrafilter ℕ} {f : ℕ → Point 2 → ℝ} {F : Point 2 → ℝ}

theorem intermediate {g k : ℝ → ℝ} (h : ∀ x, HasDerivAt g (k x) x) (y z : ℝ) :
    ∃ w, |w-z| ≤ |y-z| ∧ g y - g z = k w * (y-z) := by
  let p (s : ℝ) := z + s*(y-z)
  let v s := k (p s) * (y-z)
  have hd (s) : HasDerivAt (g ∘ p) (v s) s := by
    have hp : HasDerivAt p (y-z) s := by
      simpa [p] using (((hasDerivAt_id' s).mul_const (y-z)).const_add z)
    exact (h (p s)).comp s hp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (g ∘ p) v zero_lt_one
    (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn (fun s _ => hd s)
  refine ⟨p t,?_,?_⟩
  · rw [show p t - z = t*(y-z) by unfold p; ring,abs_mul,abs_of_pos ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2.le
  simpa only [Function.comp_apply,show p 0 = z by simp [p],show p 1 = y by unfold p; ring,
    sub_zero,div_one] using he.symm

theorem Germ.comp (h : Germ u f F) {g k : ℕ → ℝ → ℝ} {G K : ℝ → ℝ}
    (hd : ∀ i s, HasDerivAt (g i) (k i s) s)
    (hg : ∀ x : ℝ, ∀ y : ℕ → ℝ, Tendsto y u (𝓝 x) → Tendsto (fun i => g i (y i)) u (𝓝 (G x)))
    (hk : ∀ x : ℝ, ∀ y : ℕ → ℝ, Tendsto y u (𝓝 x) → Tendsto (fun i => k i (y i)) u (𝓝 (K x))) :
    Germ u (fun i => g i ∘ f i) (G ∘ F) := by
  refine ⟨fun p y hy => hg _ _ (h.tracks _ _ hy),?_⟩
  intro p y z hy hz
  obtain ⟨A,hA,ha⟩ := h.slope _ _ _ hy hz
  choose w hw he using fun i => intermediate (hd i) (f i (y i)) (f i (z i))
  have hx := h.tracks _ _ hz
  have hi := ((h.tracks _ _ hy).sub hx).abs
  rw [sub_self,abs_zero] at hi
  have ht : Tendsto w u (𝓝 (F p)) := by
    refine hx.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hi)
    rw [dist_comm,Real.dist_eq]
    exact hw i
  refine ⟨(|K (F p)|+1)*A,by positivity,?_⟩
  filter_upwards [ha,(hk _ _ ht).abs.eventually_le_const (lt_add_one _)] with i hi' hk'
  rw [Function.comp_apply,Function.comp_apply,he,abs_mul,mul_assoc]
  exact mul_le_mul hk' hi' (abs_nonneg _) (by positivity)

theorem differentiable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → Point 2 → ℝ} {s : ℕ → X} {x : X} (hs : Tendsto s u (𝓝 x))
    (hg : ∀ y, ContDiffAt ℝ 1 (Function.uncurry g) (x,y)) :
    Germ u (fun i => g (s i)) (g x) := by
  refine ⟨fun y z hz => (hg y).continuousAt.tendsto.comp (hs.prodMk_nhds hz),?_⟩
  intro p y z hy hz
  obtain ⟨K,V,hV,hK⟩ := (hg p).exists_lipschitzOnWith
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [(hs.prodMk_nhds hy).eventually hV,(hs.prodMk_nhds hz).eventually hV] with i hi hj
  have ht := hK.dist_le_mul (s i,y i) hi (s i,z i) hj
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive
end
