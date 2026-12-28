module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Center
public import UniqueCFT.Lattice.Report.Local

/-! A conditional change of a single letter can be made against
the old product distribution. The same product remains outside
the conditional comparison when the letter center changes too. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open UniqueCFT.Report (Law splice)
open Function (update)

variable {A I E : Type} [Fintype A] [Fintype I] [DecidableEq I]
    (p : I → Law A)

theorem exchange (i : I) (q : Law A) (f : (I → A) → ℝ) :
    (Law.array (update p i q)).mean f =
      (Law.array p).mean (fun x => q.mean (fun a => f (update x i a))) := by
  let u := update p i q
  let s := Finset.univ.erase i
  have he (j) (hj : j ∈ s) : p j = u j :=
    (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm
  rw [← Law.pair_right (Law.array p) (Law.array u) f,Law.swap_mean he,Law.pair_mean]
  refine congrArg (Law.array p).mean (funext fun x => ?_)
  let g (j : I) (a : A) := if j = i then f (update x i a) else 1
  have hs (y : I → A) : splice s x y = update x i (y i) := by
    funext j
    by_cases hj : j = i <;> simp [s,splice,hj]
  have ht (y : I → A) : f (splice s x y) = ∏ j, g j (y j) := by
    simp [hs,g]
  change (Law.array u).mean (fun y => f (splice s x y)) = _
  simp_rw [ht]
  rw [Law.array_factor,Fintype.prod_eq_single i]
  · simp only [g,ite_true,u,Function.update_self]
  exact fun j hj => by simp [g,hj]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] (X : I → A → E)
    {f : E → ℝ} {L : ℝ}

def noise (y : I → A) := ∑ i, offset (p i) (X i) (y i)

def shifted (f : E → ℝ) (u : E) :=
  (Law.array p).mean (fun y => f (u + noise p X y))

theorem shifted_update (i : I) (q : Law A) (f : E → ℝ) (u : E) :
    shifted (update p i q) X f u = (Law.array p).mean (fun y =>
      q.mean (fun a =>
        f (u + (∑ j ∈ Finset.univ.erase i, offset (p j) (X j) (y j)) + offset q (X i) a))) := by
  rw [shifted,exchange]
  refine congrArg (Law.array p).mean (funext fun y => congrArg q.mean (funext fun a => ?_))
  rw [noise,← Finset.sum_erase_add _ _ (Finset.mem_univ i),Function.update_self,
    Function.update_self,← add_assoc]
  refine congrArg f (congrArg (· + _) (congrArg (u + ·) ?_))
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem Control.one (h : Control f L) (i : I) (q : Law A) (u : E)
    {w : ℝ} (hw : ∀ a, ‖X i a‖ ≤ w) :
    |shifted (update p i q) X f u - shifted p X f u| ≤
      6*L*w^2 * ∑ a, |q.mass a - (p i).mass a| := by
  have he := shifted_update p X i (p i) f u
  rw [Function.update_eq_self] at he
  rw [shifted_update,he,← Law.mean_sub]
  exact (Law.array p).abs_mean_bound fun _ => h.replace q (p i) (X i) _ hw

theorem Control.exchange (h : Control f L) (q : I → Law A) (u : E)
    (w : I → ℝ) (hw : ∀ i a, ‖X i a‖ ≤ w i) :
    |shifted p X f u - shifted q X f u| ≤
      ∑ i, 6*L*(w i)^2 * ∑ a, |(p i).mass a - (q i).mass a| := by
  let mix (s : Finset I) (i : I) := if i ∈ s then p i else q i
  have he (s : Finset I) : |shifted (mix s) X f u - shifted q X f u| ≤
      ∑ i ∈ s, 6*L*(w i)^2 * ∑ a, |(p i).mass a - (q i).mass a| := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have hu : mix (insert i s) = update (mix s) i (p i) := by
        funext j
        by_cases hj : j = i <;> simp [mix,hj]
      rw [hu,Finset.sum_insert hi]
      refine (abs_sub_le _ (shifted (mix s) X f u) _).trans (add_le_add ?_ ih)
      have hb := h.one (mix s) X i (p i) u (hw i)
      rwa [show mix s i = q i from ite_eq_right hi] at hb
  simpa only [mix,Finset.mem_univ,ite_true] using he Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
end
