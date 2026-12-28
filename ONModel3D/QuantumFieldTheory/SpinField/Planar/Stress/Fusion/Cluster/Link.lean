module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Pair.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Passage

/-!
# Links and terminal pair estimate for arbitrary charge geometry

The two-point bound depends only on the separation of unlike charges.
An auxiliary mark in the next shell remains separated from the entire
central box. The constants agree with the odd-shell iteration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology


variable {ν : State} {z : UnitFn} {Γ : Gauge} {u r ε H B C M T η : ℝ} {S : Stack}

theorem separated_link (hc : Ring.Control ν z Γ) (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ i j : Site, u / 4 ≤ dist (point n i) (point n j) →
      |link ν z n i j| ≤ 256 * Γ.rate u := by
  filter_upwards [hc.edge (by positivity : 0 < u / 4)] with n hn i j hij
  have h₀ : 0 ≤ link ν z n i j :=
    mul_nonneg (sq_nonneg _) (Threshold.twoPoint_nonneg hc.free _)
  rw [abs_of_nonneg h₀]
  exact (hn i j hij).trans (by linarith only [hc.quarter hu, Γ.pos hu])

private theorem four_link {n : ℕ} {p q v w : Site} {a b : ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hp : |link ν z n p v| ≤ a) (hq : |link ν z n q v| ≤ a)
    (hp' : |link ν z n p w| ≤ b) (hq' : |link ν z n q w| ≤ b) :
    Cloud.site ν z n [p, q] [v, w] ≤ 2 * (a * b) := by
  let f (y : Site) := max |link ν z n p y| |link ν z n q y|
  have hf : 0 ≤ f := fun _ => le_max_of_le_left (abs_nonneg _)
  have h (i : Site) (hi : i ∈ [p, q]) (j : Site) (_ : j ∈ [v, w]) :
      link ν z n i j ≤ 1 * f j := by
    rw [one_mul]
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact le_max_of_le_left (le_abs_self _)
    rw [List.mem_singleton.mp hi']
    exact le_max_of_le_right (le_abs_self _)
  have hb : Cloud.site ν z n [p, q] [v, w] ≤ 2 * (f v * f w) := by
    simpa only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, show (((0 + 1 + 1 : ℕ).factorial) : ℝ) = 2 by norm_num] using
      Cloud.site_bound hν z n [p, q] [v, w] (fun _ => 1) f (fun _ => zero_le_one) hf h
  exact hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (max_le hp hq) (max_le hp' hq') (hf w) ((abs_nonneg _).trans hp)) zero_le_two)

theorem four_bound (hc : Ring.Control ν z Γ) (hr : 0 < r)
    (hcomp : Γ.Comparable r 16) (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ p q v w : Site, Inner n r u p q v → Between n r w →
      |fourAt ν z n Γ u p q v w| ≤ 2097152 := by
  filter_upwards [separated_link hc hu, link_bound_at hc hr] with n hl hm p q v w hi hw
  have hb := four_link hc.free (hl p v hi.left) (hl q v hi.right)
    (hm p w hi.first hw) (hm q w hi.second hw)
  obtain ⟨hk, hr'⟩ := kernel_inv_at hcomp hw
  rw [abs_of_nonneg (four_nonneg_at hc.free z n Γ hu p q v w hw), fourAt,
    div_le_iff₀ hk, div_le_iff₀ (Γ.pos hu)]
  have hle := mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp hr') (Γ.pos hu).le
  exact hb.trans (by linarith only [hle])

/-- The inward iteration finishes with two unlike-pair estimates. -/
theorem terminal (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ {P N : List Site} {p q v : Site},
      Target n H B d P N → Inner n ε u p q v →
      |tripleAt S ν z n Γ B P N u p q v| ≤
        256 * (|singleAt S ν z n Γ B P N p| + |singleAt S ν z n Γ B P N q|) +
        3 * price d T * (Γ.rate ε / Γ.rate u) := by
  filter_upwards [h.neutral d hB hu, h.excess d hB hu, separated_link h.control hu]
    with n hn he hl P N p q v ht ha
  have hm {x y : Site} (hx : Inner n ε u x y v) :
      mixedAt S ν z n Γ B P N u x y v ≤ 256 * |singleAt S ν z n Γ B P N y| +
        price d T * (Γ.rate ε / Γ.rate u) := by
    refine mixed_upper_at h.control.free hu (hl x v hx.left) ?_
    simpa [Replica.Gate.pack] using
      hn ht hx.mixed hx.mixed.reverse (by simp) (by simp) rfl
  refine pair_of_mixed_at h.control.free (h.pos.trans_le hB) hu (hm ha) (hm ha.swap) ?_
  simpa [Replica.Gate.pack] using he ht ha.surplus (by simp) (by simp) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster
end
