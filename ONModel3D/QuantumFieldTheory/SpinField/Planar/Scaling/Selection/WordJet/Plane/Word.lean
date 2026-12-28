module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Pencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Origin

/-! Identifying the translated magnetic word from ordinary scalar
readings on the same set of directions used for interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset PowerSeries

variable {I : Type} {S : Finset I} {G : I → Form}

theorem Graded.sum (h : ∀ i ∈ S, Graded (G i)) : Graded (∑ i ∈ S, G i) := by
  intro k
  rw [map_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi k

theorem Graded.prod (h : ∀ i ∈ S, Graded (G i)) : Graded (∏ i ∈ S, G i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact Graded.one
  | @insert i S hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Graded.scalar (c : ℝ) : Graded (C (Polynomial.C c)) := by
  intro i
  rw [coeff_C]
  split <;> simp

theorem pack_scalar (a c : ℝ) : pack a (C (Polynomial.C c)) = C (C c) := by
  ext d h
  rw [coeff_pack]
  cases d <;> cases h <;> simp [coeff_C, Polynomial.coeff_C]

def word (t : Change) (f : Panel t) : Form :=
  ∑ x ∈ t.atoms, C (Polynomial.C (t.q x)) *
    (f x none 1 * ∏ i ∈ t.legs, f x (some i) 2)

variable {t : Change} {f : Panel t} {a : ℝ}

theorem Fits.graded_word (h : Fits t a f) : Graded (word t f) :=
  Graded.sum fun x hx => (Graded.scalar _).mul
    ((h.graded x hx _ _).mul (Graded.prod fun _ _ => h.graded x hx _ _))

theorem Fits.pack_word (h : Fits t a f) : pack a (word t f) = t.atSource := by
  rw [word, map_sum, Change.atSource]
  refine sum_congr rfl fun x hx => ?_
  simp only [map_mul, pack_scalar, map_prod, ← h.scaled x hx, original]

theorem sample_word (t : Change) (f : Panel t) (r : ℝ) (j : ℕ) :
    coeff j (sample r (word t f)) = ∑ x ∈ t.atoms, t.q x *
      coeff j (sample r (f x none 1) * ∏ i ∈ t.legs, sample r (f x (some i) 2)) := by
  have he (c : ℝ) : sample r (C (Polynomial.C c)) = C c := by
    rw [sample, PowerSeries.map_C]
    simp
  simp only [word, map_sum, map_mul, he, map_prod, coeff_C_mul]

theorem identify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Fits t a f) (ha : 0 < a) {p : FormalMultilinearSeries ℝ E ℝ} {x y : E} (j : ℕ)
    (he : ∀ r ∈ range (j+1), ∑ w ∈ t.atoms, t.q w *
      coeff j (sample (r:ℝ) (f w none 1) * ∏ i ∈ t.legs, sample (r:ℝ) (f w (some i) 2)) =
        p j (fun _ => x + (r:ℝ) • y)) :
    coeff j t.atSource = coeff j (along p (a • x) y) := by
  have hi : Set.InjOn (fun i : ℕ => (i:ℝ)) (range (j+1)) := Nat.cast_injective.injOn
  have hd {g : Form} (hg : Graded g) :
      (coeff j g).degree < ((range (j+1)).card : WithBot ℕ) := by
    rw [card_range]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hg j)))
  have heq : coeff j (word t f) = coeff j (pencil p x y) := by
    rw [Lagrange.eq_interpolate hi (hd h.graded_word),
      Lagrange.eq_interpolate hi (hd (pencil_graded p x y))]
    refine Lagrange.interpolate_eq_of_values_eq_on _ _ (fun i hi => ?_)
    rw [← coeff_sample, sample_word, he i hi, ← pencil_sample p x y (i:ℝ) j, coeff_sample]
  rw [← h.pack_word, ← pencil_pack p x y ha]
  simp only [pack, RingHom.comp_apply, coeff_rescale, coeff_map, heq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
