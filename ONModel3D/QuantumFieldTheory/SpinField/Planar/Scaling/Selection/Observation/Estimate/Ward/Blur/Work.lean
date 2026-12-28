module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Condition

/-! # The averaged lattice work is a single signed measurement -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples Probe blur blur_delta blur_sub blur_sum blur_eq)
open Discrete.Cover (Law Layout Plateau box_le horizon wordRadius pairRadius Sizes FixedRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {n q m M r H : ℕ} {x : Fin n → Site} {a s : Spacing} {h ξ σ t : ℝ}

open Equator.Trace.Source.Local (mask weighted signed evaluate_signed smear_circulation)

variable {l : ℕ} {U : Raw} {B : ℝ}

theorem main_term (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U l B) (hf : Supported D (samples ν a i.f))
    (k : Fin i.n) (b j : Fin 3) (y : Site) :
    ∑ x ∈ points ν a i, weight ν a i.f x *
      (triple r (potential a H (x k) b j) y * circulation ν U i.l x b j y) =
      Probe.evaluate hU (signed D (mask (samples ν a i.f) k
        (fun z => triple r (potential a H z b j) y)) i.l ν b j y) := by
  rw [evaluate_signed _ _ _ hν hU]
  refine Eq.trans ?_ ((Source.Local.weighted ν a i.f hf k
    (fun z => triple r (potential a H z b j) y) (fun x => circulation ν U i.l x b j y)).trans
    (smear_circulation D _ i.l hν hU b j y))
  symm
  refine tsum_eq_sum fun x hx => ?_
  rw [not_not.mp (mt Tail.mem_points.mpr hx),zero_mul]

theorem word_pair (p : Layout m (wordRadius a h) M x) (hr : 3*r ≤ m)
    (F : Fin 3 → Site → ℝ) :
    pair (thicken (box M)) F (wordField a h r x) =
    ∑ k, ∑ i, ∑ j, ∑ y ∈ box M, triple r (potential a (wordRadius a h) (x k) i j) y *
      pair (frame i j y) F (loop i j y) := by
  let A (k : Fin n) : Difference.Tensor :=
    fun i j => triple r (potential a (wordRadius a h) (x k) i j)
  refine Eq.trans (b := ∑ k, pair (thicken (box M)) F (curl (A k))) ?_
    (Finset.sum_congr rfl fun k _ => pair_curl _ _ (fun y hy i j =>
      potential_zero a p hr k i j (fun hz => hy (box_le (Nat.sub_le ..) hz))))
  unfold pair
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  simp only [A,wordField_eq,Finset.sum_mul]

theorem main_work (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U l B) (hf : Supported D (samples ν a i.f))
    (hn : 0 < i.n) (hM : 0 < M) (hm : 8 ≤ m) (hH : 4*m+4 ≤ wordRadius a h)
    (hr : 3*r ≤ m) (hl : ∀ x ∈ points ν a i, Layout m (wordRadius a h) M x) :
    2 * a.val * (∑ x ∈ points ν a i, weight ν a i.f x *
      (velocity ν i.l x - Tail.gradient ν a U i.l (wordWindow a m M hM hn h r) x)) =
    Probe.evaluate hU (mainProbe ν a D i h M r) := by
  let f (x : Fin i.n → Site) k b j y :=
    triple r (potential a (wordRadius a h) (x k) b j) y * circulation ν U i.l x b j y
  calc
    _ = ∑ x ∈ points ν a i, weight ν a i.f x *
        (∑ k, ∑ b, ∑ j, ∑ y ∈ box M, f x k b j y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [mul_left_comm,identity hν hU (word_rigid (hl x hx) hm hH hn hr)]
      exact congrArg (weight ν a i.f x * ·) (word_pair (hl x hx) hr _)
    _ = _ := by
      simp only [mainProbe,map_sum,← main_term hν hU hf,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Finset.sum_comm

theorem reference_work (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U l B)
    (hg : Supported D (samples ν a (fun _ : Fin 2 => Tail.truncate s p)))
    (hq : 0 < q) (hM : 0 < M) (hm : 8 ≤ m) (ho : 8 * wordRadius a h ≤ M)
    (hr : 3*r ≤ m) (hl : ∀ x ∈ nodes ν a s p q, Layout m (pairRadius a h x) M x)
    (hH : ∀ x ∈ nodes ν a s p q, 4*m+4 ≤ pairRadius a h x) :
    2 * a.val * (∑ x ∈ nodes ν a s p q, pairWeight ν a s p q x *
      (velocity ν (fun _ => 0) x - Tail.gradient ν a U (fun _ => 0) (pairWindow a m M hM h r) x)) =
    Probe.evaluate hU (referenceProbe ν a D s p q h M r) :=
  pairProbe_work hν hU hg hq (fun x hx => pair_rigid (hl x hx) hm (hH x hx) ho hr)
    (fun x _ => pairField_eq a h r x)
    (fun x hx _ hy i j => joint_zero (hl x hx) ho hr i j
      (fun hz => hy (box_le (Nat.sub_le ..) hz))) (fun _ => 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
