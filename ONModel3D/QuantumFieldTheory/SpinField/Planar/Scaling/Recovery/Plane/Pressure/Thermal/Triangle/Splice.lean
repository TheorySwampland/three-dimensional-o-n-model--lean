module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Rectangle.Interval

/-! A rectangle whose longer dimension is two corner widths plus k
has a middle transfer to the power k, including the square k = 0. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Frame

variable {C : Type} (m : ℕ+)

open Balance (reflected)

def short : Pair m C × Unit ≃ Wire (m+m) C :=
  (Equiv.prodPUnit _).trans (folded m)

variable [dc : DecidableEq C]

def bridge : Matrix (Unit × Unit) (Pair m C) ℝ :=
  fun _ z => if z.1 = z.2 then 1 else 0

variable [Fintype C]

theorem bridge_gram (T : Matrix (Pair m C) (Pair m C) ℝ) (r r' s s' : Wire m C) :
    (∑ a, ∑ b, bridge m (a,b) (r,s) * bridge m (a,b) (r',s')) =
      (T^0) (r,r') (s,s') := by
  simp only [Fintype.sum_unique,bridge,pow_zero,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

variable (V : C → ℝ) (B E : C → C → ℝ)
    (hV : ∀ z, 0 ≤ V z) (hE : ∀ a b, (∑ w, E a w * E b w) = B a b)

include hV hE in
theorem fits_short : Fits m V B E (m+m) (short m) (bridge m) := by
  intro x y t u
  refine (rect_join m m m V B E hE x y t.1.1 u.1.1
    (t.1.2 ∘ Fin.rev) (u.1.2 ∘ Fin.rev)).trans ?_
  unfold panel
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [rect_reverse m m V B E (comm B E hE) r y,twice,twice,
    square m V B E hV,square m V B E hV]
  simp [bridge]

def Splice (p : ℕ+) (k : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (α : Pair m C × U ≃ Wire p C)
      (M : Matrix (U × U) (Pair m C) ℝ), Fits m V B E p α M ∧
      ∀ r r' s s', (∑ a, ∑ b, M (a,b) (r,s) * M (a,b) (r',s')) =
        (reflected (stripe m V B E)^k) (r,r') (s,s')

include hV hE in
theorem splice (p : ℕ+) (k : ℕ) (hp : p.val = 2*m.val+k) :
    Splice m V B E p k := by
  by_cases hk : 0 < k
  · let K : ℕ+ := ⟨k,hk⟩
    have he : p = m+(K+m) := by
      apply Subtype.ext
      change p.val = m.val+(k+m.val)
      omega
    rw [he]
    refine ⟨Wire K C,inferInstance,extended m K,middleRect K m V B E,
      fits_long m V B E hV hE K,?_⟩
    rw [show dc = Classical.typeDecidableEq C from Subsingleton.elim _ _]
    exact middleRect_gram K m V B E hE
  have he : p = m+m := by
    apply Subtype.ext
    change p.val = m.val+m.val
    omega
  rw [he,show k = 0 by omega]
  exact ⟨Unit,inferInstance,short m,bridge m,fits_short m V B E hV hE,bridge_gram m _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle.Frame
end
