module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Algebra

/-! The raw bound is uniform over every allowed exterior word of
bounded length. Varying one coefficient vector at a time therefore
gives a common approximation error for all those words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled

open Filter
open Cloud (Stage cluster)
open Collision.Ring (Stack)
open Collision.Evolution (Fits Budget Band size)
open Replica.Free (Legs)
open scoped Topology

theorem product_abs {k : ℕ} {F : ℕ → ℕ → ℕ → ℕ → ℝ} {M : ℝ}
    (v w : ℝ × ℝ) (hf : ∀ i j l m, i+j = 2 → l+m = k+k+2 → |F i j l m| ≤ M) :
    |product k v w F| ≤ 2 * size v * (2 * size w * M) := by
  have hz : product k v w (fun _ _ _ _ => 0) = 0 := by simp [product, Evolution.combine]
  have he := product_bound (k := k) (F := F) (G := fun _ _ _ _ => 0) (E := M)
    v w (by simpa only [sub_zero] using hf)
  rwa [hz, sub_zero] at he

theorem product_difference {k : ℕ} {F : ℕ → ℕ → ℕ → ℕ → ℝ} {M : ℝ}
    (V W v w : ℝ × ℝ) (hf : ∀ i j l m, i+j = 2 → l+m = k+k+2 → |F i j l m| ≤ M) :
    |product k V W F - product k v w F| ≤
      2 * size (V-v) * (2 * size W * M) + 2 * size v * (2 * size (W-w) * M) := by
  refine (abs_sub_le _ (product k v W F) _).trans ?_
  rw [← product_sub_left, ← product_sub_right]
  exact add_le_add (product_abs _ _ hf) (product_abs _ _ hf)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem approx (hs : Fits Q A S) (k d : ℕ) {V W : ℕ → ℝ × ℝ} {v w : ℝ × ℝ}
    (hv : Tendsto V atTop (𝓝 v)) (hw : Tendsto W atTop (𝓝 w)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → P.length + N.length ≤ d →
      |pair ν z S k (V n) (W n) a P N - pair ν z S k v w a P N| ≤ ε := by
  obtain ⟨M, _, hb⟩ := raw_bound hs (2 + (k+k+2) + d)
  let err (x : (ℝ × ℝ) × (ℝ × ℝ)) :=
    2 * size (x.1-v) * (2 * size x.2 * M) + 2 * size v * (2 * size (x.2-w) * M)
  have hc : Continuous err := by unfold err size; fun_prop
  have ht := (hc.tendsto (v,w)).comp (hv.prodMk_nhds hw)
  rw [show err (v,w) = 0 by simp [err, size]] at ht
  filter_upwards [ht.eventually_le_const hε] with n hn
  filter_upwards [hb] with a ha P N hp hd
  refine le_trans (product_difference (k := k) (F := raw ν z S a P N) (M := M)
    (V n) (W n) v w ?_) hn
  intro i j l m hij hlm
  exact ha hp i j l m (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
