module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Packet

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Radial

/-! Move the center of a split insertion and dilate every coordinate
simultaneously. The two magnetic dimensions of the pair cancel against
the power in the point-splitting coefficient. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ h r : ℝ} {n : ℕ}

theorem split_distinct {y : Config 2 n} (hy : Function.Injective y)
    (hd : ∀ i, h < radius (y i)) (hh : 0 < h) (k : Fin 3) (s : Bool) :
    Function.Injective (Fin.cons (h • faceDirection k s)
      (Fin.cons (-(h • faceDirection k s)) y)) := by
  have hu := smul_ne_zero hh.ne' (faceDirection_ne_zero k s)
  have hm : ∀ i, radius (h • faceDirection k s) < radius (y i) :=
    fun i => by rw [radius_smul hh.le, faceDirection_unit, mul_one]; exact hd i
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨?_, hy⟩⟩
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      exact fun he => hu (neg_eq_self.mp he)
    · rw [Fin.cons_succ]
      exact fun he => (hm j).ne (congrArg radius he.symm)
  · rintro ⟨i, hi⟩
    exact (hm i).ne ((radius_neg _).symm.trans (congrArg radius hi.symm))

theorem dilate_spin (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) (v : Point 2) (hr : 0 < r) :
    spin G n l (fun i => r • (1 : Tensor).mulVec (x i) + v) =
      r ^ (-(n : ℝ) * Δ) * spin G n l x :=
  (conformal_spin hc n l x hx).1 1 v r (by simp) hr

private theorem move_word (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r) (hh : 0 < h)
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y)
    (hd : ∀ i, h < radius (y i)) (x : Point 2) (k : Fin 3) (s : Bool) (i : Fin 2) :
    G (n+2) (Fin.cons (.inl i) (Fin.cons (.inl i) (.inl ∘ l)))
      (Fin.cons (x + (r * h) • faceDirection k s)
        (Fin.cons (x - (r * h) • faceDirection k s) (fun j => r • y j + x))) =
    r ^ (-((n + 2 : ℕ) : ℝ) * Δ) *
      G (n+2) (Fin.cons (.inl i) (Fin.cons (.inl i) (.inl ∘ l)))
        (Fin.cons (h • faceDirection k s) (Fin.cons (-(h • faceDirection k s)) y)) := by
  let z : Config 2 (n+2) := Fin.cons (h • faceDirection k s) (Fin.cons (-(h • faceDirection k s)) y)
  have he := dilate_spin hc (Fin.cons i (Fin.cons i l)) (split_distinct hy hd hh k s) x hr
  have hp : (fun j => r • (1 : Tensor).mulVec (z j) + x) =
      Fin.cons (x + (r * h) • faceDirection k s)
        (Fin.cons (x - (r * h) • faceDirection k s) (fun j => r • y j + x)) := by
    funext j
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun _ => ?_) a) j
    · simp [z, smul_smul]
      exact add_comm _ _
    · simp [z, smul_neg, smul_smul, sub_eq_add_neg]
      exact add_comm _ _
    · simp [z]
  erw [hp] at he
  simpa only [spin, Fin.comp_cons] using he

theorem amplitude_mul (Δ B : ℝ) (hr : 0 < r) (hh : 0 < h) :
    amplitude Δ B (r * h) = r ^ (2 * Δ - 3) * amplitude Δ B h := by
  rw [amplitude, amplitude, mul_left_comm (2 : ℝ) r h,
    Real.mul_rpow hr.le (mul_nonneg (by norm_num) hh.le)]
  ring

theorem move_split (hc : G.IsConformal (fun _ => Δ)) (hr : 0 < r) (hh : 0 < h)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y)
    (hd : ∀ i, h < radius (y i)) (x : Point 2) :
    splitStress G Δ B (r * h) A x (.inl ∘ l) (fun i => r • y i + x) =
      r ^ (-(n : ℝ) * Δ - 3) * splitStress G Δ B h A 0 (.inl ∘ l) y := by
  have he : r ^ (-(n : ℝ) * Δ - 3) = r ^ (2 * Δ - 3) * r ^ (-((n+2 : ℕ) : ℝ) * Δ) := by
    rw [← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  have ha := amplitude_mul Δ B hr hh
  unfold amplitude at ha
  rw [he]
  simp only [splitStress, ha, move_word hc hr hh l hy hd x, zero_add, zero_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
