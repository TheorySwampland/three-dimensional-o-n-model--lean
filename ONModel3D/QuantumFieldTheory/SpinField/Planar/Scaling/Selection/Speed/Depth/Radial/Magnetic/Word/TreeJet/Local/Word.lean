module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum one leg of a jointly observed record against its own marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] {I : ι → Type}
    [∀ i, Fintype (I i)] {k n : ℕ} {r δ η M K ε : ℝ}
    (Q : Model Ω) (P : ∀ i, Kernel Ω (I i))

omit [Fintype Ω] in
theorem marginal (i : ι) (a : Ω) (f : I i → ℝ) :
    ∑ y, (Kernel.independent P).prob a y * f (y i) =
      ∑ z, (P i).prob a z * f z := by
  let g (j : ι) (u : I j) := if h : j = i then f (h ▸ u) else 1
  have he (y : ∀ j, I j) : f (y i) = ∏ j, g j (y j) := by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ h
      simp [g,h]
    simp
  simp_rw [he]
  simp only [Kernel.independent,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j z => (P j).prob a z * g j z),prod_eq_single i]
  · simp [g]
  · intro j _ h
    simp [g,h,(P j).total]
  simp

theorem marginal_charge (i : ι) (f : I i → ℝ) :
    ∑ y, Q.charge (Kernel.independent P) y * f (y i) =
      ∑ z, Q.charge (P i) z * f z := by
  simp only [Model.charge,Model.mass,sum_mul,mul_assoc]
  rw [sum_comm,sum_comm (f := fun z a => Q.base a * ((P i).prob a z * f z))]
  simp only [← mul_sum,marginal]

omit [Fintype ι] [∀ i, Fintype (I i)] in
theorem change_cost (f g : ∀ i, I i → Direction) (hK : 1 ≤ K)
    (hf : ∀ i y, testNorm k r (f i y) ≤ K) (hg : ∀ i y, testNorm k r (g i y) ≤ K)
    (y : ∀ i, I i) (D : Finset ι) :
    testNorm k r ((∏ i ∈ D, f i (y i)) - ∏ i ∈ D, g i (y i)) ≤
      (∑ i ∈ D, testNorm k r (f i (y i) - g i (y i))) * K^D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have hp := zero_le_one.trans hK
    have hx : testNorm k r (∏ j ∈ D, g j (y j)) ≤ K^D.card := by
      simpa only [prod_const] using WordJet.prod_le (test_one k r).le D
        (fun j => g j (y j)) (B := fun _ => K) fun j _ => hg j _
    rw [prod_insert hi,prod_insert hi,sum_insert hi,card_insert_of_notMem hi]
    let F := ∏ j ∈ D, f j (y j)
    let G := ∏ j ∈ D, g j (y j)
    rw [show f i (y i)*F-g i (y i)*G =
      (f i (y i)-g i (y i))*G+f i (y i)*(F-G) by ring,add_mul]
    refine (map_add_le_add _ _ _).trans (add_le_add ?_ ?_)
    · exact (map_mul_le_mul _ _ _).trans
        (mul_le_mul_of_nonneg_left (hx.trans (pow_le_pow_right₀ hK (Nat.le_succ _))) (apply_nonneg ..))
    refine (map_mul_le_mul _ _ _).trans
      ((mul_le_mul (hf i _) ih (apply_nonneg ..) hp).trans_eq ?_)
    rw [pow_succ]
    ring

theorem changed_fare (f g : ∀ i, I i → Direction) (hK : 1 ≤ K)
    (hf : ∀ i y, testNorm k r (f i y) ≤ K) (hg : ∀ i y, testNorm k r (g i y) ≤ K)
    (hc : ∀ i, Q.fare (P i) k r (f i-g i) ≤ ε) :
    Q.fare (Kernel.independent P) k r
      ((fun y => ∏ i, f i (y i)) - fun y => ∏ i, g i (y i)) ≤
        Fintype.card ι * ε * K^(Fintype.card ι) := by
  unfold Model.fare
  simp only [Pi.sub_apply]
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (change_cost f g hK hf hg y univ)
    (Q.charge_nonneg ..)).trans ?_
  simp only [← mul_assoc,← sum_mul,card_univ]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hK) _)
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun i _ => le_trans ?_ (hc i)).trans_eq ?_
  · exact (marginal_charge Q P i (fun z => testNorm k r (f i z-g i z))).le
  simp only [sum_const,card_univ,nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

/-! Pay for one change of the constant term per leg by the marginal of the true joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] {I : ι → Type}
    [∀ i, Fintype (I i)] {k n : ℕ} {r δ η M K ε : ℝ}
    (Q : Model Ω) (P : ∀ i, Kernel Ω (I i))

omit [DecidableEq ι] [∀ i, Fintype (I i)] in
theorem product_bound {f : ∀ i, I i → Direction} (_hK : 0 ≤ K)
    (hf : ∀ i y, testNorm k r (f i y) ≤ K) (y : ∀ i, I i) :
    testNorm k r (∏ i, f i (y i)) ≤ K^(Fintype.card ι) := by
  simpa only [prod_const,card_univ] using WordJet.prod_le (test_one k r).le univ
    (fun j => f j (y j)) (B := fun _ => K)
    (fun j _ => hf j _)

theorem change_average (h : Q.Faithful (Kernel.independent P) k r δ η)
    (f g : ∀ i, I i → Direction) (hK : 1 ≤ K) (hd : 0 ≤ δ)
    (hf : ∀ i y, testNorm k r (f i y) ≤ K) (hg : ∀ i y, testNorm k r (g i y) ≤ K)
    (hc : ∀ i, Q.fare (P i) k r (f i-g i) ≤ ε) :
    testNorm k r (Q.law (∏ i, report (P i) (f i)) - Q.law (∏ i, report (P i) (g i))) ≤
      ((1+δ) * (Fintype.card ι * ε) + 2*η)*K^(Fintype.card ι) := by
  have hk := zero_le_one.trans hK
  rw [report_independent,report_independent]
  refine (h.change _ _ (K := K^(Fintype.card ι)+K^(Fintype.card ι)) (by positivity)
    (fun y => (map_sub_le_add _ _ _).trans (add_le_add (product_bound hk hf y)
      (product_bound hk hg y)))).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (changed_fare Q P f g hK hf hg hc) (by positivity))
    le_rfl).trans_eq (by ring)

section
variable {A : Type} [Fintype A] {S : Finset Site} {J : ι → Type} [∀ i, Fintype (J i)]
    {M : Model (↥S → A)} {T : ∀ i, Kernel (↥S → A) (I i)}
    {R : ∀ i, Kernel (↥S → A) (J i)} {U : ι → Set Site}

omit [DecidableEq ι] in
theorem project_product (h : ∀ i, Passage M k r δ η (U i) (T i) (R i))
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (he : 0 ≤ η)
    (hK : 3 ≤ K) (f : ∀ i, J i → Direction) (hf : ∀ i y, testNorm k r (f i y) ≤ K/3)
    (hs : Pairwise fun i j => Disjoint (U i) (U j)) :
    testNorm k r (M.law (∏ i, report (R i) (f i)) -
      M.law (∏ i, report (T i) (M.predict (T i) (R i) k r δ (f i)))) ≤
      η*Fintype.card ι*K^(Fintype.card ι) := by
  have hk : 0 ≤ K := by linarith only [hK]
  have hp (i : ι) : Weight M k r (U i) (report (R i) (f i))
      (report (T i) (M.predict (T i) (R i) k r δ (f i))) K η 1 := by
    unfold Weight
    rw [pow_one,Nat.cast_one,mul_one]
    exact ((h i).paired hd hu he (f i) (by positivity : 0 ≤ K/3) (hf i)).mono
      (Set.Subset.refl _) (by linarith only) (mul_le_mul_of_nonneg_left (by linarith only [hk]) he)
  have ht := Weight.product univ (fun i _ => hp i) fun _ _ _ _ e => hs e
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using Pair.close ht
end

section
variable {A : Type} [Fintype A] {S : Finset Site} {J : ι → Type} [∀ i, Fintype (J i)]
    {M : Model (↥S → A)} {T : ∀ i, Kernel (↥S → A) (I i)}
    {R : ∀ i, Kernel (↥S → A) (J i)} {U : ι → Set Site}

theorem reprice (h : ∀ i, Passage M k r δ η (U i) (T i) (R i))
    (ha : M.Faithful (Kernel.independent T) k r δ η)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (he : 0 ≤ η) (hK : 3 ≤ K)
    (f : ∀ i, J i → Direction) (g : ∀ i, I i → Direction)
    (hf : ∀ i y, testNorm k r (f i y) ≤ K/3)
    (hg : ∀ i y, testNorm k r (g i y) ≤ K)
    (hs : Pairwise fun i j => Disjoint (U i) (U j))
    (hc : ∀ i, M.fare (T i) k r (M.predict (T i) (R i) k r δ (f i)-g i) ≤ η) :
    testNorm k r (M.law (∏ i, report (R i) (f i)) -
      M.law (∏ i, report (T i) (g i))) ≤
      η*(3*K)^(Fintype.card ι+1) := by
  let p i := M.predict (T i) (R i) k r δ (f i)
  have hK' : 1 ≤ K := by linarith only [hK]
  have hp (i) (y) : testNorm k r (p i y) ≤ K :=
    (M.predict_bound _ _ hd hu _ (hf i) y ((h i).positive _)).trans (by linarith only)
  rw [← sub_add_sub_cancel _ (M.law (∏ i, report (T i) (p i))) _]
  refine (map_add_le_add _ _ _).trans
    ((add_le_add (project_product h hd hu he hK f hf hs)
      (change_average M T ha p g hK' hd hp hg hc)).trans ?_)
  let m := Fintype.card ι
  have hi : (m:ℝ) + 1 ≤ (3:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      push_cast
      linarith only [ih,Nat.cast_nonneg (α := ℝ) m]
  have hm : (m:ℝ) + (1+δ)*m + 2 ≤ (3:ℝ)^m * (3*K) := by
    have ha := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hi,ha,Nat.cast_nonneg (α := ℝ) m,
      mul_le_mul_of_nonneg_left hK' (by positivity : 0 ≤ (3:ℝ)^m)]
  rw [pow_succ,mul_pow]
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm he)
    (pow_nonneg (zero_le_one.trans hK') m)
  unfold m at hn
  linarith only [hn]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
