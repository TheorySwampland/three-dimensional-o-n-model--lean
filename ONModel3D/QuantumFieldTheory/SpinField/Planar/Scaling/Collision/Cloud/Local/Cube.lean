module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Cube.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound

/-! Repeated sampling of a fixed cube, or of its lattice reflection,
is local. Two independent samples collide with arbitrarily small
probability once the physical cutoff and then the mesh are small. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Replica.Free (Dose mirrorDose mirrorDose_support)
open NonGaussian.Harmonic.Spatial (point unit unit_zero)
open Collision.Ring (Wall)

variable {α : Type*} {L : Filter α} {n : α → ℕ} {r : ℝ} {A : Set (Point 2)}

theorem atom_prob (i : Site) : Prob (atom i) := ⟨atom_nonneg i,sum_atom i _⟩

theorem local_atom {x : α → Site} (hx : ∀ᶠ a in L, point (n a) (x a) ∈ A) :
    Local L n (fun a => [atom (x a)]) 1 A where
  length := Eventually.of_forall fun _ => rfl
  prob := Eventually.of_forall fun a w hw => (List.mem_singleton.mp hw).symm ▸ atom_prob (x a)
  supported := by
    filter_upwards [hx] with a ha w hw i hi
    rw [List.mem_singleton.mp hw,atom,Finsupp.support_single _ one_ne_zero] at hi
    rwa [Finset.mem_singleton.mp hi]
  scattered := fun _ _ => ⟨1,one_pos,Eventually.of_forall fun _ => List.pairwise_singleton _ _⟩

private theorem cutoff (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 125 * δ ^ 3 / r ^ 3 ≤ ε := by
  let δ := min 1 (ε * r ^ 3 / 125)
  have hd : 0 < δ := by unfold δ; positivity
  have hm : δ ^ 3 ≤ δ := pow_le_of_le_one hd.le (min_le_left ..) (by decide)
  exact ⟨δ,hd,(div_le_iff₀ (pow_pos hr _)).mpr
    ((le_div_iff₀' (by norm_num : (0:ℝ) < 125)).mp (hm.trans (min_le_right ..)))⟩

private theorem repeat_local (hr : 0 < r) (k : ℕ) (w : α → Dose)
    (hp : ∀ a, Prob (w a))
    (hs : ∀ᶠ a in L, ∀ i ∈ (w a).support, point (n a) i ∈ A)
    (hm : ∀ δ : ℝ, 0 < δ → ∀ᶠ a in L, ∀ y : Site,
      sum (w a) (fun i => if δ ≤ dist (point (n a) i) (point (n a) y) then 0 else 1) ≤
        125 * δ ^ 3 / r ^ 3) :
    Local L n (fun a => List.replicate k (w a)) k A where
  length := Eventually.of_forall fun _ => List.length_replicate
  prob := Eventually.of_forall fun a v hv => (List.mem_replicate.mp hv).2.symm ▸ hp a
  supported := by
    filter_upwards [hs] with a ha v hv
    rwa [(List.mem_replicate.mp hv).2]
  scattered := by
    intro ε hε
    obtain ⟨δ,hδ,hδε⟩ := cutoff hr hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hm δ hδ] with a ha
    refine List.pairwise_replicate.mpr (.inr ?_)
    have h₁ := (hp a).2
    simp only [sum,mul_one] at h₁
    unfold near
    refine le_trans (b := (∑ i ∈ (w a).support, w a i) * ε) ?_ (by rw [h₁,one_mul])
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ((hp a).1 i)
    simp_rw [dist_comm (point (n a) i)]
    exact (ha i).trans hδε

theorem local_cube (hn : Tendsto n L atTop) (x : Point 2) (hr : 0 < r) (k : ℕ) :
    Local L n (fun a => List.replicate k (cube (n a) x r)) k (Metric.closedBall x (2*r)) := by
  refine repeat_local hr k (fun a => cube (n a) x r) (fun a => cube_prob _ _ _) ?_ ?_
  · filter_upwards [hn.eventually (Ring.cube_near hr)] with a ha i hi
    rw [cube_support] at hi
    exact Metric.mem_closedBall.mpr (ha x i hi)
  · intro δ hδ
    filter_upwards [hn.eventually (cube_small hr hδ)] with a ha
    exact ha x

private theorem mirror_dist_le (w : Wall) (x y : Point 2) :
    dist (w.mirror x) (w.mirror y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have h := norm_le_pi_norm (x - y) i
  rw [Pi.sub_apply] at h
  rw [Pi.sub_apply,Wall.mirror,Wall.mirror]
  by_cases hi : i = w.axis
  · rw [ite_eq_left hi,ite_eq_left hi,sub_sub_sub_cancel_left,norm_sub_rev]
    exact h
  · rw [ite_eq_right hi,ite_eq_right hi]
    exact h

theorem local_mirror_cube (hn : Tendsto n L atTop) (w : Wall) (x : Point 2)
    (hr : 0 < r) (k : ℕ) :
    Local L n (fun a => List.replicate k (mirrorDose w.axis (w.height (n a)) (cube (n a) x r)))
      k (Metric.closedBall (w.mirror x) (3*r)) := by
  refine repeat_local hr k (fun a => mirrorDose w.axis (w.height (n a)) (cube (n a) x r))
    (fun _ => (cube_prob ..).mirror _ _) ?_ ?_
  · filter_upwards [hn.eventually (Ring.cube_near hr),(unit_zero hn).eventually_le_const hr]
      with a ha hmesh i hi
    rw [mirrorDose_support,cube_support] at hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    refine Metric.mem_closedBall.mpr ((dist_triangle _ (w.mirror (point (n a) j)) _).trans ?_)
    have h₁ := (w.dist_mirror (n a) j).trans hmesh
    have h₂ := (mirror_dist_le w _ _).trans (ha x j hj)
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  · intro δ hδ
    filter_upwards [hn.eventually (cube_mirror hr hδ)] with a ha
    exact ha w x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
