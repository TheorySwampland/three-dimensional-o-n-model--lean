module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Prediction

/-! Degreewise reversal is preserved by clipping, division and the actual conditional forecast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Finset WordJet PowerSeries TreeJet
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {P : Kernel Ω I} {T : Kernel Ω J}
    {a : Equiv.Perm Ω} {e : Equiv.Perm I} {d : Equiv.Perm J}
    {k : ℕ} {r δ : ℝ} {u v w z : Direction}

def Same (k : ℕ) (v w : Direction) : Prop := ∀ i ≤ k, coeff i v = coeff i w

theorem Same.mul (h : Same k u v) (h' : Same k w z) : Same k (u*w) (v*z) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun j hj => ?_
  have he := mem_antidiagonal.mp hj
  rw [h _ (by omega : j.1 ≤ k),h' _ (by omega : j.2 ≤ k)]

theorem Same.cancel (h : Same k (u*v) (u*w)) (hu : coeff 0 u = 1) : Same k v w := by
  have hn : constantCoeff u ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,hu]
    exact one_ne_zero
  have hh := Same.mul (u := u⁻¹) (v := u⁻¹) (fun _ _ => rfl) h
  rwa [← mul_assoc,← mul_assoc,PowerSeries.inv_mul_cancel _ hn,one_mul,one_mul] at hh

theorem Same.test (h : Same k u v) (r : ℝ) :
    testNorm k r (u-1) = testNorm k r (v-1) := by
  simp only [testNorm,radius_eq]
  refine sum_congr rfl fun i hi => ?_
  rw [map_sub (coeff i),map_sub (coeff i),h i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem Same.clip (h : Same k u v) (r δ : ℝ) : Same k (clip k r δ u) (clip k r δ v) := by
  rw [TreeJet.clip,TreeJet.clip,h.test r]
  split
  · exact h
  exact fun _ _ => rfl

theorem Same.ratio (h : Same k u v) (h' : Same k w z)
    (hw : coeff 0 w = 1) (hz : coeff 0 z = 1) (r δ : ℝ) :
    Same k (ratio k r δ u w) (ratio k r δ v z) := by
  refine Same.cancel ?_ (clip_zero (k := k) (r := r) (δ := δ) hw)
  have h₁ := (h'.clip r δ).mul (w := TreeJet.ratio k r δ v z) (z := TreeJet.ratio k r δ v z)
    (fun _ _ => rfl)
  rw [ratio_eq hz] at h₁
  rw [ratio_eq hw]
  exact fun i hi => ((h.clip r δ) i hi).trans (h₁ i hi).symm

def Commutes (P : Kernel Ω I) (a : Equiv.Perm Ω) (e : Equiv.Perm I) : Prop :=
  ∀ w i, P.prob (a w) (e i) = P.prob w i

def Invariant (Q : Model Ω) (k : ℕ) (a : Equiv.Perm Ω) : Prop :=
  ∀ w, Same k (Q.weight (a w)) (Q.weight w)

def Signed (f : I → Direction) (k : ℕ) (e : Equiv.Perm I) : Prop :=
  ∀ i, Same k (f (e i)) (-f i)

omit [Fintype Ω] in
theorem Commutes.join (ht : Commutes T a d) (hp : Commutes P a e) :
    Commutes (T.join P) a (d.prodCongr e) := by
  rintro w ⟨o,i⟩
  exact congrArg₂ (· * ·) (ht w o) (hp w i)

theorem Invariant.mass (hq : Invariant Q k a) (hp : Commutes P a e) (i : I) :
    Q.charge P (e i) = Q.charge P i := by
  symm
  unfold Model.charge Model.mass
  refine Fintype.sum_equiv a _ _ fun w => ?_
  exact (congrArg₂ (· * ·) (hq w 0 (Nat.zero_le _)) (hp w i)).symm

theorem Invariant.row (hq : Invariant Q k a) (hp : Commutes P a e) (i : I) :
    Same k (Q.tilt P (e i)) (Q.tilt P i) := by
  have he := hq.mass hp i
  unfold Model.charge at he
  rw [Model.tilt,Model.tilt,Model.density,Model.density,he]
  split
  · exact fun _ _ => rfl
  refine Same.mul (fun _ _ => rfl) ?_
  intro n hn
  simp only [Model.raw,Model.law,map_sum,coeff_mul_C]
  symm
  refine Fintype.sum_equiv a _ _ fun w => ?_
  exact (congrArg₂ (· * ·) (hq w n hn) (hp w i)).symm

theorem Invariant.transfer (hq : Invariant Q k a) (ht : Commutes T a d) (hp : Commutes P a e)
    {f g : I → Direction} {c : Direction} (hf : ∀ i, Same k (f (e i)) (c*g i)) (r δ : ℝ)
    (o : J) : Same k (Q.predict T P k r δ f (d o)) (c*Q.predict T P k r δ g o) := by
  intro n hn
  simp only [Model.predict,mul_sum,map_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hc : Q.conditional T P (d o) (e i) = Q.conditional T P o i :=
    congrArg₂ (· / ·) (hq.mass (ht.join hp) (o,i)) (hq.mass ht o)
  have hx : Same k (Q.adjustment T P k r δ (d o) (e i)) (Q.adjustment T P k r δ o i) :=
    Same.ratio (hq.row (ht.join hp) (o,i)) (hq.row ht o)
      (Q.density_zero _) (Q.density_zero _) r δ
  rw [hc]
  have he := ((Same.mul (u := C (Q.conditional T P o i)) (v := C (Q.conditional T P o i))
    (fun _ _ => rfl) hx).mul (hf i)) n hn
  rw [mul_left_comm c]
  exact he.symm

theorem Invariant.update (hq : Invariant Q k a) (ht : Commutes T a d) (hp : Commutes P a e)
    {f : I → Direction} (hf : Signed f k e) (r δ : ℝ) :
    Signed (Q.predict T P k r δ f) k d := by
  intro o
  rw [← neg_one_mul]
  exact hq.transfer ht hp (fun i => by rw [neg_one_mul]; exact hf i) r δ o

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
