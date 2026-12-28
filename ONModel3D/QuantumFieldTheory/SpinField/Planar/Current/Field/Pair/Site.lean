module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Distinct

/-! Pure-sign insertions retain precisely the choices on different
open strands. Recover their original slot labels site by site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ} {P : Stitch (At R n)}
  {m : ℕ} (t : Fin m → V) (e : Marks (At R n) P (width t))

def retain (i : Fin m) : Position (P (t i)) 2 :=
  resize (two t i).symm (e (t i))

private theorem resize_back {H : Type} {p : Pairing H} {r k : ℕ} (h : r = k)
    (q : Position p r) : resize h (resize h.symm q) = q := by
  subst r
  rfl

theorem retain_eq (i : Fin m) (a : Bool) :
    strand P (t i) (retain t e i) a = seen e (which t i a) := by
  have hs {H : Type} {p : Pairing H} {r : ℕ} (h : r = 2) (q : Position p r) :
      (resize h.symm q).val (finTwoEquiv.symm a,false) =
        q.val (Fin.cast h.symm (finTwoEquiv.symm a),false) := by
    subst r
    rfl
  exact congrArg (fun h : At R n (t i) => (diagram P).piece h.val) (hs (two t i) (e (t i)))

theorem which_inj (i : Fin m) : Function.Injective (which t i) := by
  intro a b hab
  have h := eq_of_heq (Sigma.mk.inj hab).2
  exact finTwoEquiv.symm.injective (Fin.cast_injective _ h)

def recover (hd : distinct e) : ListAt P t :=
  fun i => ⟨retain t e i,
    fun a b he => which_inj t i (hd.2 ((retain_eq t e i a).symm.trans
      (he.trans (retain_eq t e i b)))),
    fun a => (retain_eq t e i a).symm ▸ hd.1 (which t i a)⟩

theorem encode_recover (ht : Function.Injective t) (hd : distinct e) :
    encode t (recover t e hd) = e := by
  funext x
  by_cases hx : x ∈ Set.range t
  · obtain ⟨i,rfl⟩ := hx
    rw [encode_at _ _ ht]
    exact resize_back _ _
  refine Subtype.ext (Function.Embedding.ext fun j => ?_)
  have hi : j.1.val < width t x := j.1.isLt
  have hz : width t x = 0 := ite_eq_right hx
  omega

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem distinct_price (ht : Function.Injective t) (hd : distinct e) (b : V → Bool) :
    reward b e = ∏ i, cost (R := R) (n := n) (t i) := by
  obtain ⟨f⟩ := ordered_solution _ _ (distinct_ordered e hd b)
  have he := observed_eq t ht b e f
  rw [used_exact e hd b] at he
  exact mul_right_cancel₀ (by positivity : (2:ℝ) ^ (∑ x, width t x) ≠ 0) he

theorem zero_price (hd : ¬distinct e) {b : V → Bool} {d : Bool}
    (hb : ∀ i : LabelIndex (width t), b i.1 = d) : reward b e = 0 := by
  have he := count_same e hb
  rw [ite_eq_right hd,mul_eq_zero] at he
  rw [reward,he.resolve_right (by positivity),zero_mul,zero_div]

theorem pure (P : Stitch (At R n)) (ht : Function.Injective t) {b : V → Bool} {d : Bool}
    (hb : ∀ i : LabelIndex (width t), b i.1 = d) :
    ratio (width t) b P =
      ∑ f : ListAt P t, if distinct (encode t f) then ∏ i, cost (R := R) (n := n) (t i)
        else 0 := by
  rw [ratio_sum]
  let S := Finset.univ.image (encode (P := P) t)
  have hz (u : Marks (At R n) P (width t)) (_ : u ∈ Finset.univ) (hu : u ∉ S) :
      reward b u = 0 :=
    zero_price t u (fun hd => hu (Finset.mem_image.mpr
      ⟨_,Finset.mem_univ _,encode_recover t u ht hd⟩)) hb
  rw [← Finset.sum_subset (Finset.subset_univ S) hz]
  unfold S
  rw [Finset.sum_image (encode_inj t ht).injOn]
  refine Finset.sum_congr rfl fun f _ => ?_
  split
  · exact distinct_price t _ ht ‹_› b
  exact zero_price t _ ‹_› hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end

/-! A pure four-leg insertion at one site is exactly its overlap
weight. The two layers give the same one-point expectation and
their mixed product is a product of physical Fourier coefficients. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open MeasureTheory StatisticalMechanics PhaseDiagram XY XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ} {P : Stitch (At R n)}

def one (x : V) : Fin 1 → V := fun _ => x

theorem one_inj (x : V) : Function.Injective (one x) := fun _ _ _ => Subsingleton.elim _ _

variable [Fintype V] [Fintype E]

theorem one_distinct (x : V) (f : ListAt P (one x)) : distinct (encode (one x) f) := by
  have ht := one_inj x
  constructor
  · intro u
    obtain ⟨i,a,rfl⟩ := which_all _ u
    rw [seen_eq _ _ ht]
    exact marked_open _ _ _ _
  intro u v
  obtain ⟨i,a,rfl⟩ := which_all _ u
  obtain ⟨j,b,rfl⟩ := which_all _ v
  obtain rfl : i = j := Subsingleton.elim _ _
  rw [seen_eq _ _ ht,seen_eq _ _ ht]
  exact fun h => congrArg _ ((marks (one x) f i).strand.injective h)

variable [DecidableEq V]

theorem ratio_site (P : Stitch (At R n)) (x : V) (b : V → Bool) :
    ratio (width (one x)) b P = (pattern P).site x := by
  have ht (i : LabelIndex (width (one x))) : b i.1 = b x := by
    obtain ⟨j,d,rfl⟩ := which_all _ i
    rfl
  rw [pure _ P (one_inj x) ht]
  simp only [one_distinct,ite_true,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_pi,Fin.prod_univ_one]
  exact (atSite_sum P x).symm

def second (x : V) : V → ℤ := Pi.single x (2:ℤ)

omit [Fintype V] in
theorem at_one (x y : V) :
    source (width (one x) y) true = 2 * second x y := by
  by_cases he : y = x
  · subst y
    rw [show width (one x) x = 2 from two _ 0]
    simp [source,second]
  have hn : y ∉ Set.range (one x) := by
    rintro ⟨i,hi⟩
    exact he hi.symm
  simp [source,width,hn,second,he]

theorem character_second (x : V) : integerCharge (second x) = evaluation x ^ 2 :=
  integerCharge_single x 2

omit [DecidableEq V] in
theorem character_add (A B : V → ℤ) :
    integerCharge (A+B) = integerCharge A * integerCharge B := by
  simp only [integerCharge,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

def site (P : Stitch (At R n)) (x : V) := (pattern P).site x

theorem right_mean (R : Rotor V E) (x : V) :
    (∫ ω : Draw R, site ω.2.2 x ∂law R) = R.moment x 2 ^ 2 := by
  have hk : second x + -second x = fun _ => source 0 true := by funext x; simp [source]
  have hl : second x - -second x = fun y => source (width (one x) y) true := by
    funext y
    rw [Pi.sub_apply,Pi.neg_apply,at_one]
    ring
  have he := (paired_integral R _ _ 0 _ (fun _ => true) (fun _ => true) hk hl).2
  simpa only [site,ratio_zero,ratio_site,one_mul,integerCharge_neg,character_second,
    Rotor.moment,Rotor.read,XY.Current.fourier_inv,sq] using he

theorem left_mean (R : Rotor V E) (x : V) :
    (∫ ω : Draw R, site ω.2.1 x ∂law R) = R.moment x 2 ^ 2 := by
  have hk : second x + second x = fun y => source (width (one x) y) true := by
    funext y
    rw [Pi.add_apply,at_one]
    ring
  have hl : second x - second x = fun _ => source 0 true := by funext x; simp [source]
  have he := (paired_integral R _ _ _ 0 (fun _ => true) (fun _ => true) hk hl).2
  simpa only [site,ratio_zero,ratio_site,mul_one,character_second,Rotor.moment,sq] using he

def H (R : Rotor V E) (x y : V) := R.read (evaluation x ^ 2 / evaluation y ^ 2)
def N (R : Rotor V E) (x y : V) := R.read (evaluation x ^ 2 * evaluation y ^ 2)

theorem cross_mean (R : Rotor V E) (x y : V) :
    (∫ ω : Draw R, site ω.2.2 x * site ω.2.1 y ∂law R) = H R x y * N R x y := by
  let A := second x + second y
  let B := -(second x - second y)
  have hk : A+B = fun u => source (width (one y) u) true := by
    funext u
    rw [at_one]
    simp only [A,B,Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
    ring
  have hl : A-B = fun u => source (width (one x) u) true := by
    funext u
    rw [at_one]
    simp only [A,B,Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
    ring
  have he := (paired_integral R A B _ _ (fun _ => true) (fun _ => true) hk hl).2
  simp only [A,B,ratio_site,integerCharge_neg,integerCharge_sub,character_add,character_second,
    Rotor.read,XY.Current.fourier_inv] at he
  rw [mul_comm]
  exact (integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end
