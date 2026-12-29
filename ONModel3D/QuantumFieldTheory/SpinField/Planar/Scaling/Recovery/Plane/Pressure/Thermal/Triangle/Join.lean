module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Corner.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Rectangle

/-! Joining the two equal-height halves and reversing the upper half
gives the six-panel decomposition in the physical order of the faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Frame

variable {C : Type} (m : ℕ+)

abbrev Pair (C : Type) := Wire m C × Wire m C

def reversal : Equiv.Perm (Wire m C) where
  toFun x := x ∘ Fin.rev
  invFun x := x ∘ Fin.rev
  left_inv x := funext fun i => by simp
  right_inv x := funext fun i => by simp

def folded : Pair m C ≃ Wire (m+m) C :=
  ((Equiv.refl _).prodCongr (reversal m)).trans (Fin.appendEquiv m.val m.val)

def extended (k : ℕ+) : Pair m C × Wire k C ≃ Wire (m+(k+m)) C :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl _).prodCongr ((Equiv.prodComm _ _).trans
      (((Equiv.refl _).prodCongr (reversal m)).trans (Fin.appendEquiv k.val m.val)))).trans
      (Fin.appendEquiv m.val (k.val+m.val)))

theorem folded_apply (x : Pair m C) :
    folded m x = Fin.append x.1 (x.2 ∘ Fin.rev) := rfl

theorem extended_apply (k : ℕ+) (x : Pair m C × Wire k C) :
    extended m k x = Fin.append x.1.1 (Fin.append x.2 (x.1.2 ∘ Fin.rev)) := rfl

theorem twice (x : Wire m C) : (x ∘ Fin.rev) ∘ Fin.rev = x :=
  funext fun i => by simp

variable [Fintype C] (V : C → ℝ) (B E : C → C → ℝ)
    (hV : ∀ z, 0 ≤ V z) (hE : ∀ a b, (∑ w, E a w * E b w) = B a b)

include hE in
theorem comm (a b : C) : B a b = B b a := by
  rw [← hE,← hE]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

include hE in
theorem divide (p : ℕ+) (x y : Pair m C) (t u : Wire p C) :
    rect p (m+m) V B E (folded m x) (folded m y) t u =
      ∑ w, rect p m V B E x.1 y.1 t w * rect p m V B E x.2 y.2 u w := by
  refine (rect_swap ..).trans ((rect_join m m p V B E hE t u x.1 y.1
    (x.2 ∘ Fin.rev) (y.2 ∘ Fin.rev)).trans ?_)
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [rect_swap m p,rect_reverse m p V B E (comm B E hE),twice,twice,rect_swap m p]

variable {U : Type} [Fintype U]

def Fits (p : ℕ+) (α : Pair m C × U ≃ Wire p C)
    (M : Matrix (U × U) (Pair m C) ℝ) : Prop :=
  ∀ x y t u, rect p m V B E x y (α t) (α u) =
    panel (Corner.blade m V B E) M x y t u

include hE in
theorem Fits.split (p : ℕ+) {α : Pair m C × U ≃ Wire p C}
    {M : Matrix (U × U) (Pair m C) ℝ} (h : Fits m V B E p α M)
    (x y : Wire (m+m) C) (t u : Wire p C) :
    rect p (m+m) V B E x y t u =
      let F := Corner.blade m V B E
      Triangle.split (close F) (extend F M) ((folded m).symm x,(folded m).symm y)
        (α.symm t,α.symm u) := by
  dsimp only
  rw [← split_eq]
  conv_lhs =>
    rw [← (folded m).apply_symm_apply x,← (folded m).apply_symm_apply y,
      divide m V B E hE,← α.sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← h,← h,α.apply_symm_apply,α.apply_symm_apply]

include hV in
theorem square (x y t u : Wire m C) :
    rect m m V B E x y t u = quad (Corner.blade m V B E) t x y u :=
  Corner.factor m V B E hV x y t u

include hV hE in
theorem fits_long (k : ℕ+) :
    Fits m V B E (m+(k+m)) (extended m k)
      (fun w z => rect k m V B E z.1 z.2 w.1 w.2) := by
  intro x y t u
  refine (rect_join m (k+m) m V B E hE x y t.1.1 u.1.1
    (Fin.append t.2 (t.1.2 ∘ Fin.rev)) (Fin.append u.2 (u.1.2 ∘ Fin.rev))).trans ?_
  unfold panel
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  erw [rect_join k m m V B E hE r y t.2 u.2 (t.1.2 ∘ Fin.rev) (u.1.2 ∘ Fin.rev),Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rect_reverse m m V B E (comm B E hE) s y,twice,twice,
    square m V B E hV,square m V B E hV]
  rw [mul_comm (rect k m ..),← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Frame
end
