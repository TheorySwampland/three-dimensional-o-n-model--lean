module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Mirror.Definition

/-! Adjunction of a signed insertion. The same permutation transports
locations, signs and component labels. A common positive dilation then
identifies the two normalized cylinder readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

theorem reading_reindex (g : Geometry K Δ) (q : Fin n → Bool) {z : Config 2 n}
    (hz : Function.Injective z) (e : Fin m ≃ Fin n) :
    reading K Δ (q ∘ e) (z ∘ e) = reading K Δ q z := by
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))) _ _ fun l => ?_
  change (product q l).re * cylinder (magneticExtension K) Δ l z =
    (product (q ∘ e) (l ∘ e)).re * cylinder (magneticExtension K) Δ (l ∘ e) (z ∘ e)
  rw [cylinder_reindex g.conformal l hz e]
  exact congrArg (fun v : ℂ => v.re * _) (e.prod_comp (fun i => leg (q i) (l i))).symm

theorem reading_scale (g : Geometry K Δ) (q : Fin n → Bool) {z : Config 2 n}
    (hz : Function.Injective z) (hs : 0 < s) :
    reading K Δ q (s • z) = reading K Δ q z := by
  refine Finset.sum_congr rfl fun l _ => congrArg ((product q l).re * ·) ?_
  simpa only [Matrix.one_mulVec,add_zero] using! cylinder_scale g.conformal l hz hs

namespace Slice

private def cycle (l m n : ℕ) : Fin ((l+m)+n) ≃ Fin (m+(l+n)) :=
  calc
    Fin ((l+m)+n) ≃ Fin (l+m) ⊕ Fin n := finSumFinEquiv.symm
    _ ≃ (Fin l ⊕ Fin m) ⊕ Fin n := Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)
    _ ≃ (Fin m ⊕ Fin l) ⊕ Fin n := Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)
    _ ≃ Fin m ⊕ (Fin l ⊕ Fin n) := Equiv.sumAssoc _ _ _
    _ ≃ Fin m ⊕ Fin (l+n) := Equiv.sumCongr (Equiv.refl _) finSumFinEquiv
    _ ≃ Fin (m+(l+n)) := finSumFinEquiv

private theorem cycle_append {l : ℕ} {α : Type} (x : Fin l → α) (y : Fin m → α) (z : Fin n → α) :
    Fin.append y (Fin.append x z) ∘ cycle l m n = Fin.append (Fin.append x y) z := by
  funext i
  cases i using Fin.addCases with
  | left i => cases i using Fin.addCases <;> simp [cycle]
  | right i => simp [cycle]

private theorem charges (P : Slice s) (a b : Sheet) :
    Fin.append (fun i => !(a.q i)) (P.mirror.push b).q ∘ cycle P.n a.n b.n =
      Fin.append (fun i => !((P.push a).q i)) b.q := by
  refine (cycle_append (fun i => !(P.q i)) (fun i => !(a.q i)) b.q).trans ?_
  change _ = Fin.append (fun i : Fin (P.n+a.n) => !(Fin.append P.q a.q i)) b.q
  funext i
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.addCases <;> simp
  | right i => simp

private theorem points (P : Slice s) (a b : Sheet) :
    Fin.append a.outer (P.mirror.push b).z ∘ cycle P.n a.n b.n =
      s • Fin.append (P.push a).outer b.z := by
  refine (cycle_append (s • P.outer) a.outer (s • b.z)).trans ?_
  change _ = s • Fin.append (inversion ∘ Fin.append P.z (s • a.z)) b.z
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Pi.smul_apply,Fin.append_left,Fin.append_left]
    cases i using Fin.addCases with
    | left i => simp [Sheet.outer]
    | right i => simp [Sheet.outer,inv_scale P.pos,smul_inv_smul₀ P.pos.ne']
  | right i => simp

theorem adjoint (g : Geometry K Δ) (P : Slice s) (a b : Sheet) :
    gram K Δ (P.push a) b = gram K Δ a (P.mirror.push b) := by
  have hj (X Y : Sheet) : Function.Injective (Fin.append X.outer Y.z) :=
    (X.word (fun _ => 0)).joint_distinct (Y.word (fun _ => 0))
  let left := fun i => !((P.push a).q i)
  let right := Fin.append (fun i => !(a.q i)) (P.mirror.push b).q
  exact (reading_scale g (Fin.append left b.q) (hj (P.push a) b) P.pos).symm.trans
    ((congrArg₂ (reading K Δ) (charges P a b).symm (points P a b).symm).trans
      (reading_reindex g right (hj a (P.mirror.push b)) (cycle P.n a.n b.n)))

end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
