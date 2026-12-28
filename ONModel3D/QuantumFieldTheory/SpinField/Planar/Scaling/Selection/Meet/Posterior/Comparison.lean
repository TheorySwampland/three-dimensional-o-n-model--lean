module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory
import Mathlib.Tactic.Positivity

/-! The internal comparison and the formal response use the same
actual detector. The neutral projection of the limiting operator is
only used for constructing the inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior

open Asymptotics Real Filter Finset
open scoped Topology

open Green Resolvent Trajectory

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {a δ : ι → ℝ} {n : ι → ℕ} {m : ℕ} {L R : H →L[ℝ] G}
    {P D : H →L[ℝ] X} {ρ K : ℝ} {U V : ι → ℤ → H →L[ℝ] G} {M : Mode L R P ρ K}

/-- Interior estimate with the *actual* detector at the origin.
The auxiliary spectral projection need not be a cylinder reading. -/
theorem tests (hD : ∀ x, D (M.anchor x) = x) (hρ : 0 < ρ) (hK : 0 < K)
    (hL : ‖R‖+‖L‖ ≤ K) (ha : PositiveScale l a) (hn : Large l a n)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s))
    {z : ι → ℤ → H} (hz : ∀ i : Position l a, Tendsto (fun s => z s (i.val s)) l (𝓝 0))
    (hp : (fun s => D (z s 0)) =O[l] rate a (m+1)) (j : Position l a) :
    Estimates H G X l a m (size z j) (size (l := l) (a := a) (action U V z)) := by
  obtain ⟨C,hC,hb⟩ := hp.exists_pos
  obtain ⟨N,hN,hj⟩ := j.size
  have hc := cost_ge M D hK.le
  refine ⟨cost M D,hK.trans_le hc,ρ/2,half_pos hρ,N,hN,?_⟩
  filter_upwards with T
  obtain ⟨i,hi⟩ := maximum ha T (action U V z)
  refine ⟨i,1,zero_le_one,C+1,by positivity,δ,hd,?_⟩
  filter_upwards [he,uniform_bound ha hz T,hb.bound,hj,hn T] with s hs hu hv ht hw
  have hC' : 1 ≤ C+1 := le_add_of_nonneg_left hC.le
  have hr := (rate_pos a (m+1) s).le
  have hh := norm_nonneg (size (action U V z) i s)
  refine ⟨hs.1,D,Green.equation L R,fun k => Green.equation (U s k) (V s k) k,z s,j.val s,
    ⟨localInverse M hD hρ.le hK.le⟩,fun t => (equation_bound _ _ t).trans (hL.trans hc),
    ⟨hu,?_,?_,fun t h => (equation_difference _ _ _ _ t).trans
      (hs.2 t (member.mpr (h.le.trans hw)))⟩,ht,?_⟩
  · rw [Real.norm_of_nonneg hr] at hv
    exact hv.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_left hh) hr (by positivity))
  · intro t h
    have hm : ‖action U V z s t‖ ≤ ‖size (action U V z) i s‖ :=
      ((hi s).2 t h.le).trans (Real.le_norm_self _)
    exact hm.trans ((le_add_of_nonneg_right hr).trans
      (le_mul_of_one_le_left (add_nonneg hh hr) hC'))
  · rw [size,norm_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) hC'

variable {q : ι → ℤ → FormalMultilinearSeries ℝ (H × H) G}

/-- Solve every order in the detector variable once. This choice
works simultaneously for all actual visits satisfying the real
update estimates on their respective logarithmic windows. -/
theorem centered [CompleteSpace X] [CompleteSpace G] (h : Right M)
    (hD : ∀ x, D (M.anchor x) = x) (hρ : 0 < ρ) (hK : 0 < K)
    (hL : ‖R‖+‖L‖ ≤ K) (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s))
    (hq : Growth l q) (h₀ : ∀ s i, q s i 0 = 0) (h₁ : ∀ s i, q s i 1 = 0) :
    ∃ p : ι → FormalMultilinearSeries ℝ X (Sequence H),
      Growth l (fun s => layer (p s)) ∧ (∀ s, p s 0 = 0) ∧
      (∀ y : ι → X, ∀ m : ℕ, 1 ≤ m → ∀ᶠ s in l, D (jet p m y s 0) = y s) ∧
      ∀ (a : ι → ℝ) (x : ι → ℤ → H) (y : ι → X),
        PositiveScale l a → Large l a n → (∀ᶠ s in l, ‖y s‖ ≤ a s) →
        (∀ m : ℕ, (fun s => D (x s 0) - y s) =O[l] rate a (m+1)) →
        (∀ i : Position l a, Input l a (fun s => x s (i.val s))) → Updates l a U V x q →
        System H G X X (H × H) G l a (deviation l a x p y) (defect l a U V x p y) := by
  obtain ⟨W,hW⟩ := Trajectory.inverse h hρ hK.le hd he
  obtain ⟨W',hW'⟩ := detector hW h.fixed hD hd he
  have hg := hW'.growth hq h₁
  have hz := response_zero h₀ W' n
  refine ⟨response W' n q,hg,hz,fun y _ hm => hW'.center h₁ y hm,?_⟩
  intro a x y ha hn hy hp hx hu
  filter_upwards [eventually_ge_atTop 1] with m hm
  constructor
  · have hc : (fun s => D (Trajectory.difference x (response W' n q) y m s 0)) =O[l]
        rate a (m+1) := by
      refine IsBigO.trans ?_ (hp m)
      apply IsBigO.of_bound 1
      filter_upwards [hW'.center h₁ y hm] with s hs
      rw [one_mul,Trajectory.difference,map_sub,hs]
    exact tests (M := M) hD hρ hK hL ha hn hd he (small ha hy hx hg hz m) hc
  · intro i
    apply Trajectory.equation ha hy hx hg hz hq h₁ hu i
    filter_upwards [hW'.step h₁, hn.inside ha i] with s hs hi
    exact hs _ hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior
