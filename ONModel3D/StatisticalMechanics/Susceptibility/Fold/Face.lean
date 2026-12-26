module

public import ONModel3D.StatisticalMechanics.Susceptibility.Fold.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Combine

/-! Linear tests of the two folded copies on a masked set of vertices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Fold

open QuantumFieldTheory.SpinField
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge.Prediction (Side)
open Planar.Scaling.Endpoint
open Planar.IntegerCharge.Growth.Stop (sink)
open Directional (adjacent)
open Mask (ν G pair)

variable {R : ℕ} {S : Finset Site}

/-- Insert the mask in each test coefficient. -/
private theorem face (hf : FaceBound ν) (e : Side) (A B : Site → Site → ℝ)
    (hA : ∀ x ∈ box R, ∀ y ∈ adjacent x, 0 ≤ A x y)
    (hB : ∀ x ∈ box R, ∀ y ∈ adjacent x, 0 ≤ B x y)
    (d : ℝ) (hd : ∀ t, Admissible R e t →
      d ≤ G (sink R) * (1 - t 0) + ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x,
        (A x y * (1 - t y) + B x y * inside R t x)) :
    d ≤ G (sink R) * G (mirror R e 0) + ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x,
      (A x y * G (mirror R e y - y) + B x y * (G x - G (mirror R e x))) := by
  let mask (F : Site → Site → ℝ) (x y : Site) := if x ∈ S then F x y else 0
  have h (a b : Site → ℝ) :
      (∑ x ∈ box R, ∑ y ∈ adjacent x, (mask A x y * a y + mask B x y * b x)) =
        ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x, (A x y * a y + B x y * b x) := by
    rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := box R) (s₂ := S))
      (fun x hx h => Finset.sum_eq_zero fun y _ => by
        have h' : x ∉ S := fun hs => h (Finset.mem_inter.mpr ⟨hx, hs⟩)
        simp [mask, h'])]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => by
      simp [mask, (Finset.mem_inter.mp hx).2]
  have hh := hf R e (G (sink R)) (mask A) (mask B) (G_nonneg _)
    (fun x hx y hy => ite_nonneg (hA _ hx _ hy) le_rfl)
    (fun x hx y hy => ite_nonneg (hB _ hx _ hy) le_rfl) d
    (fun t h0 h1 hz => by
      rw [h (fun y => 1 - t y) (inside R t)]
      exact hd t ⟨h0,h1,hz⟩)
  rw [h (fun y => G (mirror R e y - y)) (fun x => G x - G (mirror R e x))] at hh
  exact hh

/-- Pair a loss on either copy with the surviving response on the other. -/
def loss (R : ℕ) (S : Finset Site) (t u : Site → ℝ) : ℝ :=
  G (sink R) * (1 - t 0 + (1 - u 0)) +
    ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x,
      (inside R t x * (1 - u y) + (1 - t y) * inside R u x) * G (sink R - y)

/-- Test the two masks successively, keeping the same set of initial
vertices in each test and the same sink on the outgoing leg. -/
theorem two_copy (hf : FaceBound ν) (e : Side) (d : ℝ)
    (hd : ∀ t u, Admissible R e t → Admissible R e u → d ≤ loss R S t u) :
    d ≤ 2 * (G (sink R) * G (mirror R e 0) +
      ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x, Mask.edge R e x y) := by
  let g := G (sink R) * G (mirror R e 0)
  let D (x : Site) := G x - G (mirror R e x)
  let Y (y : Site) := G (mirror R e y - y)
  let W (y : Site) := G (sink R - y)
  have ht (t : Site → ℝ) (ha : Admissible R e t) :
      d - g ≤ G (sink R) * (1 - t 0) + ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x,
        (D x * W y * (1 - t y) + Y y * W y * inside R t x) := by
    have hu := face (R := R) (S := S) hf e (fun x y => inside R t x * W y)
      (fun _ y => (1 - t y) * W y)
      (fun _ _ _ _ => mul_nonneg (inside_nonneg _ _ _) (G_nonneg _))
      (fun _ _ y _ => mul_nonneg (sub_nonneg.mpr (ha.2.1 y)) (G_nonneg _))
      (d - G (sink R) * (1 - t 0)) (fun u hu => by
        rw [sub_le_iff_le_add', ← add_assoc, ← mul_add]
        refine (hd t u ha hu).trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => ?_))
        dsimp [W]
        ring)
    rw [sub_le_iff_le_add'] at hu ⊢
    rw [add_left_comm]
    refine hu.trans_eq (congrArg (_ + ·) (congrArg (g + ·) ?_))
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      by dsimp [Y,D]; ring
  have h := face (R := R) (S := S) hf e (fun x y => D x * W y) (fun _ y => Y y * W y)
    (fun x hx y hy => mul_nonneg (diff_nonneg hf e x hx y hy) (G_nonneg _))
    (fun _ _ _ _ => mul_nonneg (G_nonneg _) (G_nonneg _)) (d - g) ht
  rw [sub_le_iff_le_add'] at h
  refine h.trans_eq ?_
  rw [← add_assoc, ← two_mul, mul_add]
  simp only [D, Y, W, g, Mask.edge, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Fold
end
