module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split
import StressTensor.Conservation.Isolate
import Mathlib.Algebra.QuadraticDiscriminant

/-! A stress response that vanishes on all magnetic pairs also vanishes
in every separated mixed word. One point splitting kills its reflected
square. Reflection positivity and an inversion isolating one insertion
then remove any possible coupling to other words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Geometry ScalarStressKernel Conservation
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {n : ℕ}

/-- The stress two-point reading vanishes at distinct points in every
polarization. -/
def PairVanishes (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ (A D : Tensor) (x y : Point 2), x ≠ y → G 2 ![.inr A, .inr D] ![x, y] = 0

private theorem triple_last_zero (hc : G.IsConformal (fun _ => Δ))
    (hz : ∀ i j, threePointAmplitude hc i j = 0) {x y z : Point 2}
    (h : Function.Injective ![x, y, z]) (A : Tensor) (i : Fin 2) :
    G 3 ![.inl i, .inl i, .inr A] ![x, y, z] = 0 := by
  have hp := hc.permutation 3 ![.inl i, .inl i, .inr A] _ h (finRotate 3).symm
  have hl {α : Type} (a b c : α) : ![a, b, c] ∘ (finRotate 3).symm = ![c, a, b] := by
    funext j
    fin_cases j <;> rfl
  have hzx : z ≠ x := h.ne (show (2 : Fin 3) ≠ 0 by decide)
  have hzy : z ≠ y := h.ne (show (2 : Fin 3) ≠ 1 by decide)
  have hxy : x ≠ y := h.ne (show (0 : Fin 3) ≠ 1 by decide)
  rw [hl, hl, threePoint_shape hc _ _ _ _ _ hzx hzy hxy, hz, zero_mul, zero_mul] at hp
  exact hp.symm

theorem pair_vanishes_of_amplitude (hc : G.IsConformal (fun _ => Δ))
    (hs : HasPointSplitting G Δ B) (hz : ∀ i j, threePointAmplitude hc i j = 0) :
    PairVanishes G := by
  intro A D x y hxy
  have hx : Function.Injective (Fin.cons x ![y]) := injective_two hxy
  have ht := Splitting.tendsto_head hc.stress hs hx ![.inr D] A
  refine tendsto_nhds_unique ht ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [Splitting.eventually_injective hx] with h hh
  symm
  unfold splitStress
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ =>
    Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_))
  exact triple_last_zero hc hz (hh k s) D i

/-- Use the two-word reflection form. Its off-diagonal entry vanishes
when the first reflected square is zero. -/
theorem reflection_null (hc : G.IsConformal (fun _ => Δ))
    (a b : Word) (ha : reflectedPairing G a a = 0) : reflectedPairing G a b = 0 := by
  have he := pairing_comm hc.permutation hc.primary b a
  have hq (t : ℝ) : 0 ≤ 0 * (t * t) + 2 * reflectedPairing G a b * t +
      reflectedPairing G b b := by
    have h := hc.positive 2 ![a, b] ![t, 1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he, ha] at h
    linarith only [h]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith only [hd]

private def reflectedSingle {x : Point 2} (hx : x 0 < 0) (A : Tensor) : Word where
  length := 1
  label _ := transform frame (.inr A)
  point _ := frame.mulVec x
  distinct := Function.injective_of_subsingleton _
  positive _ := by rw [frame_time]; exact neg_pos.mpr hx

theorem plane_vanishes (hc : G.IsConformal (fun _ => Δ)) (hz : PairVanishes G)
    {x : Point 2} {y : Config 2 n} (hx : x 0 < 0) (hy : ∀ i, 0 < y i 0)
    (hd : Function.Injective (Fin.cons x y)) (A : Tensor) (l : Fin n → Fin 2 ⊕ Tensor) :
    G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y) = 0 := by
  let u := reflectedSingle hx A
  let v : Word := ⟨n, l, y, (Fin.cons_injective_iff.mp hd).2, hy⟩
  have hl : transform frame ∘ u.label = ![.inr A] := by
    funext i
    change Fin 1 at i
    fin_cases i
    exact transform_twice (.inr A)
  have hp : (fun i => frame.mulVec (u.point i)) = ![x] := by
    funext i
    change Fin 1 at i
    fin_cases i
    exact frame_twice _
  have hu : reflectedPairing G u u = 0 := by
    change G (1 + 1) (Fin.append (transform frame ∘ u.label) u.label)
      (Fin.append (fun i => frame.mulVec (u.point i)) u.point) = 0
    erw [hl, hp]
    have hne : x ≠ frame.mulVec x := fun h =>
      (lt_trans hx (show 0 < frame.mulVec x 0 by rw [frame_time]; exact neg_pos.mpr hx)).ne (congrFun h 0)
    have hll : Fin.append ![Sum.inr (α := Fin 2) A] u.label =
        ![.inr A, .inr (frame * A * frame.transpose)] := by
      funext i
      change Fin 2 at i
      fin_cases i <;> rfl
    have hxx : Fin.append ![x] u.point = ![x, frame.mulVec x] := by
      funext i
      change Fin 2 at i
      fin_cases i <;> rfl
    erw [hll, hxx]
    exact hz _ _ _ _ hne
  have h := reflection_null hc u v hu
  change G (1 + n) (Fin.append (transform frame ∘ u.label) l)
    (Fin.append (fun i => frame.mulVec (u.point i)) y) = 0 at h
  erw [hl, hp] at h
  rw [Fin.append_left_eq_cons, Fin.append_left_eq_cons] at h
  exact (reindex hc.permutation (Fin.cons (.inr A) l) hd
    (finCongr (Nat.add_comm 1 n))).symm.trans h

private theorem translate (hp : G.IsPrimary (fun _ => Δ)) (l : Fin n → Fin 2 ⊕ Tensor)
    {x : Config 2 n} (hx : Function.Injective x) (a : Point 2) :
    G n l (fun i => x i + a) = G n l x := by
  have ht := (hp n l x hx).1 1 a 1 (by simp) one_pos
  have hl : transform (1 : Tensor) ∘ l = l := by
    funext i
    cases h : l i <;> simp [h, transform]
  simpa only [hl, Matrix.one_mulVec, one_smul, Real.one_rpow, one_mul] using ht

/-- The inversion pole is chosen after the distinct configuration and
can be moved even when the first insertion lies inside the convex hull
of the spectators. -/
theorem head_vanishes (hc : G.IsConformal (fun _ => Δ)) (hz : PairVanishes G)
    {x : Point 2} {y : Config 2 n} (hd : Function.Injective (Fin.cons x y))
    (A : Tensor) (l : Fin n → Fin 2 ⊕ Tensor) :
    G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y) = 0 := by
  have hsep : QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.IsSeparated
      (Fin.cons x y) (Fin.elim0 : Config 2 0) := by
    refine Fin.append_injective_iff.mpr ⟨hd, Function.injective_of_subsingleton _, ?_⟩
    exact fun _ j => Fin.elim0 j
  obtain ⟨a, b, hx, hy, _, hn, hm, _⟩ := StressTensor.Conservation.isolate hsep
  let p := fun i => (Fin.cons x y : Config 2 (n + 1)) i + a
  let u : Fin (n + 1) → Fin 2 ⊕ Tensor := Fin.cons (.inr A) l
  have hp : Function.Injective p := fun _ _ he => hd (add_right_cancel he)
  have hp0 : ∀ i, p i ≠ 0 := by
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact hy i
  have hi := (hc.primary _ u p hp).2 hp0
  let v := fun i => transform (QFTInfra.CFT.reflection (p i)) (u i)
  let z := fun i => inversion (p i) + b
  have hi' : Function.Injective (inversion (d := 2)) := UniqueCFT.Kelvin.inv_bijective.1
  have hz' : Function.Injective z := fun _ _ h => hp (hi' (add_right_cancel h))
  have hf : G (n + 1) v z = 0 := by
    rw [← Fin.cons_self_tail z] at hz' ⊢
    rw [← Fin.cons_self_tail v]
    let Q := QFTInfra.CFT.reflection (p 0)
    exact plane_vanishes hc hz (x := z 0) (y := Fin.tail z) hn (fun i => hm i) hz'
      (Q * A * Q.transpose) (Fin.tail v)
  have hv := translate hc.primary v (hi'.comp hp) b
  change G _ v z = _ at hv
  have hw : (∏ i, radius (p i) ^ (2 * dimension (fun _ => Δ) (u i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (Real.rpow_pos_of_pos (radius_pos (hp0 i)) _).ne'
  rw [← translate hc.primary _ hd a]
  exact (mul_eq_zero.mp (hi.symm.trans (hv.symm.trans hf))).resolve_left hw

/-- Nullity holds at any tensor slot in a mixed word and at every order. -/
theorem word_vanishes (hc : G.IsConformal (fun _ => Δ)) (hz : PairVanishes G)
    (l : Fin n → Fin 2 ⊕ Tensor) {x : Config 2 n} (hx : Function.Injective x)
    (i : Fin n) {A : Tensor} (hi : l i = .inr A) : G n l x = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let π := Equiv.swap 0 i
    have h0 : (l ∘ π) 0 = .inr A := by simp [π, hi]
    have hd := hx.comp π.injective
    rw [← hc.permutation _ l x hx π, ← Fin.cons_self_tail (l ∘ π), h0]
    rw [← Fin.cons_self_tail (x ∘ π)] at hd ⊢
    exact head_vanishes hc hz hd A _

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
