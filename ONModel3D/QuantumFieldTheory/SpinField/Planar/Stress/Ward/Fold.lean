module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Isolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Scale

/-! Fix the ratio of the splitting width to the distance to one magnetic point.
Three-spin fusion then determines the leading coefficient against every
separated magnetic spectator word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open Critical.Interaction hiding radius
open QFTInfra.CFT Insertion.Radial Geometry

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2}
    {n : ℕ} {y : Config 2 n} {u v : Point 2} {Δ h : ℝ}

/-- The magnetic pair at two displaced points together with the central leg. -/
def triple (G : ScalarStressKernel 2 (Fin 2)) (i : Fin 2) (l : Fin n → Fin 2)
    (y : Config 2 n) (u v : Point 2) (s : ℝ) : ℝ :=
  ∑ a : Fin 2, G (n+3)
    (Fin.cons (.inl a) (Fin.cons (.inl a) (.inl ∘ (Fin.cons i l))))
    (Fin.cons (s • u) (Fin.cons (s • v) (Fin.cons 0 y)))

theorem triple_limit (hf : Fusion.Magnetic K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (i : Fin 2) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ c : ℝ, ∀ (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n),
      Function.Injective (Fin.cons 0 y) →
      Tendsto (fun s : ℝ => s ^ (2 * Δ) * triple G i l y u v s) (𝓝[>] 0)
        (𝓝 (c * K (n+1) (Fin.cons i l) (Fin.cons 0 y))) := by
  obtain ⟨c, hc⟩ := hf i u v hu hv huv
  refine ⟨c, fun m l z hz => (hc m l z hz).congr' ?_⟩
  filter_upwards [triple_eventually hz hu hv huv] with s hs
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a _ => ?_)
  have he := hG (m+3) (Fin.cons a (Fin.cons a (Fin.cons i l))) _ hs
  rw [Fin.comp_cons, Fin.comp_cons] at he
  exact he.symm

def headValue (G : ScalarStressKernel 2 (Fin 2)) (A : Tensor)
    (i : Fin 2) (l : Fin n → Fin 2) (y : Config 2 n) (u : Point 2) (s : ℝ) : ℝ :=
  s^3 * G (n+2) (Fin.cons (.inr A) (.inl ∘ (Fin.cons i l)))
    (Fin.cons (s • u) (Fin.cons 0 y))

def pairValue (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A : Tensor)
    (i : Fin 2) (l : Fin n → Fin 2) (y : Config 2 n) (u : Point 2) (h s : ℝ) : ℝ :=
  s^3 * splitStress G Δ B (s*h) A (s • u) (.inl ∘ (Fin.cons i l)) (Fin.cons 0 y)

theorem pair_expansion (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A : Tensor)
    (i : Fin 2) (l : Fin n → Fin 2) (y : Config 2 n) (u : Point 2)
    (hh : 0 < h) {s : ℝ} (hs : 0 < s) :
    pairValue G Δ B A i l y u h s =
      amplitude Δ B h * ∑ k, ∑ b, weight A k b *
        (s ^ (2*Δ) * triple G i l y (u+h • faceDirection k b) (u-h • faceDirection k b) s) := by
  have he : s^3 * amplitude Δ B (s*h) = amplitude Δ B h * s^(2*Δ) := by
    rw [amplitude_mul Δ B hs hh, ← mul_assoc, mul_comm _ (amplitude _ _ _)]
    congr 1
    rw [← Real.rpow_natCast s 3, ← Real.rpow_add hs]
    congr 1
    push_cast
    ring
  unfold amplitude at he
  unfold pairValue splitStress
  rw [← mul_assoc, he]
  simp only [amplitude, triple, smul_add, smul_sub, smul_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem displaced_ne (hh : 0 < h) (hd : h < radius u) (k : Fin 3) (b : Bool) :
    u + h • faceDirection k b ≠ 0 ∧ u - h • faceDirection k b ≠ 0 ∧
      u + h • faceDirection k b ≠ u - h • faceDirection k b := by
  have hp : radius (h • faceDirection k b) = h := by
    rw [radius_smul hh.le, faceDirection_unit, mul_one]
  have hn := smul_ne_zero hh.ne' (faceDirection_ne_zero k b)
  refine ⟨fun he => hd.ne ?_, fun he => hd.ne ?_, fun he => hn ?_⟩
  · rw [eq_neg_of_add_eq_zero_left he, radius_neg, hp]
  · rw [sub_eq_zero.mp he, hp]
  · rw [sub_eq_add_neg] at he
    exact neg_eq_self.mp (add_left_cancel he).symm

theorem pair_limit (hf : Fusion.Magnetic K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (i : Fin 2) (A : Tensor) (B : ℝ) (hh : 0 < h) (hd : h < radius u) :
    ∃ c : ℝ, ∀ (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n),
      Function.Injective (Fin.cons 0 y) →
      Tendsto (pairValue G Δ B A i l y u h) (𝓝[>] 0)
        (𝓝 (c * K (n+1) (Fin.cons i l) (Fin.cons 0 y))) := by
  choose c hc using fun k b => triple_limit hf hG i (displaced_ne hh hd k b).1
    (displaced_ne hh hd k b).2.1 (displaced_ne hh hd k b).2.2
  refine ⟨amplitude Δ B h * ∑ k, ∑ b, weight A k b * c k b, fun m l z hz => ?_⟩
  have ht := (tendsto_finsetSum Finset.univ fun k _ =>
    tendsto_finsetSum Finset.univ fun b _ =>
      (hc k b m l z hz).const_mul (weight A k b)).const_mul (amplitude Δ B h)
  rw [mul_assoc]
  simp only [Finset.sum_mul, mul_assoc]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (pair_expansion G Δ B A i l z u hh hs).symm

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
