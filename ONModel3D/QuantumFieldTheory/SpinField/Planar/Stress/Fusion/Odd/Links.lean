module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound

/-!
# Charge bounds with one separated mark

Each internal negative leg contributes one factor of the small-scale
kernel. The auxiliary mark costs only the outer kernel, which cancels
its normalizing denominator.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding price
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology

variable {ν : State} {z : UnitFn} {Γ : Gauge} {u r : ℝ} {n : ℕ}
    {A B : List Site} {w : Site}

theorem site_bound (hν : IsFreeBoundaryState betaChi ν)
    (hu : 0 < u) (h : A.length = B.length)
    (hl : ∀ i ∈ A, ∀ j ∈ B, |link ν z n i j| ≤ 256 * Γ.rate u) :
    |Cloud.site ν z n A B| ≤ weight B.length * (Γ.rate u) ^ B.length := by
  have ht := Γ.pos hu
  have hb := Cloud.site_bound hν z n A B (fun _ => 1) (fun _ => 256*Γ.rate u)
    (fun _ => zero_le_one) (fun _ => by positivity)
    (fun i hi j hj => by rw [one_mul]; exact (le_abs_self _).trans (hl i hi j hj))
  rw [abs_of_nonneg (Cloud.site_nonneg hν ..)]
  simpa only [weight, List.map_const', List.prod_replicate, one_pow, mul_one, h, mul_pow,
    mul_assoc] using hb

theorem site_mark (hν : IsFreeBoundaryState betaChi ν)
    (ha : Close n r u A B) (hw : Between n r w) (h : A.length = B.length + 1)
    (hl : ∀ i ∈ A, ∀ j ∈ B, |link ν z n i j| ≤ 256 * Γ.rate u)
    (hm : ∀ i ∈ A, |link ν z n i w| ≤ 256 * Γ.rate r) :
    Cloud.site ν z n A (B ++ [w]) ≤ linkCost B.length * (Γ.rate u) ^ B.length *
      (256 * Γ.rate r) := by
  let f (j : Site) := if j = w then 256*Γ.rate r else 256*Γ.rate u
  have ht := Γ.pos ha.pos
  have hr := Γ.pos hw.pos
  have hne (j) (hj : j ∈ B) : j ≠ w :=
    ne_of_apply_ne (point n) (dist_pos.mp
      ((div_pos hw.pos (by norm_num) : 0 < r/4).trans_le (hw.dist_inner (ha.minus j hj))))
  have hf : 0 ≤ f := fun j => by
    change 0 ≤ f j
    dsimp only [f]
    split <;> positivity
  have he : B.map f = B.map (fun _ => 256*Γ.rate u) :=
    List.map_congr_left fun j hj => ite_eq_right (hne j hj)
  have hb := Cloud.site_bound hν z n A (B ++ [w]) (fun _ => 1) f
    (fun _ => zero_le_one) hf (fun i hi j hj => by
      rw [one_mul]
      rcases List.mem_append.mp hj with hj | hj
      · rw [show f j = 256*Γ.rate u from ite_eq_right (hne j hj)]
        exact (le_abs_self _).trans (hl i hi j hj)
      · rw [List.mem_singleton.mp hj, show f w = 256*Γ.rate r from ite_eq_left rfl]
        exact (le_abs_self _).trans (hm i hi))
  rw [List.map_append, List.prod_append, he, List.map_const', List.map_const',
    List.prod_replicate, List.prod_replicate, one_pow, mul_one, List.map_singleton,
    List.prod_singleton, show f w = 256*Γ.rate r from ite_eq_left rfl, h] at hb
  exact hb.trans_eq (by rw [linkCost, mul_pow]; ring)

def markedWeight (ν : State) (z : UnitFn) (n : ℕ) (Γ : Gauge) (u : ℝ)
    (A B : List Site) (w : Site) : ℝ :=
  Cloud.site ν z n A (B ++ [w]) / (Γ.rate u) ^ B.length / Γ.kernel 0 (point n w)

theorem mark_bound_of_control (hc : Ring.Control ν z Γ) (hr : 0 < r)
    (hcomp : Γ.Comparable r 16) (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ {A B w}, Close n r u A B → Between n r w →
      A.length = B.length + 1 →
        |markedWeight ν z n Γ u A B w| ≤ 4096 * linkCost B.length := by
  filter_upwards [Cluster.separated_link hc hu, link_bound_at hc hr] with n hl hm A B w ha hw h
  have hb := site_mark hc.free ha hw h
    (fun i hi j hj => hl i j (ha.cross i hi j hj)) (fun i hi => hm i w (ha.plus i hi) hw)
  obtain ⟨hk,ht⟩ := kernel_inv_at hcomp hw
  have hp := pow_pos (Γ.pos hu) B.length
  rw [markedWeight, abs_div, abs_div, abs_of_pos hp, abs_of_pos hk,
    abs_of_nonneg (Cloud.site_nonneg hc.free ..), div_le_iff₀ hk, div_le_iff₀ hp]
  apply hb.trans
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp ht)
    (mul_nonneg (linkCost_nonneg B.length) hp.le)
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
