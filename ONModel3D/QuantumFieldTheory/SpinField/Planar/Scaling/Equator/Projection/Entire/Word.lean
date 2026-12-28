module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Gram
public import UniqueCFT.Field.Spectrum.Gram
public import NonzeroQFT.InsertionAnalyticConservation
public import Mathlib.Data.Nat.Pairing

/-!
# Magnetic words on an analytic test family

A finite list of real parameters specifies an ordered product of
exponentials. Pairing natural numbers indexes the corresponding
Taylor monomials and their formal adjoints by the same integer.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Complex
open Critical.Vacuum (Word pairing)
open scoped InnerProductSpace ComplexConjugate

abbrev Letter (P : Set RealTest) := Fin 2 × P
abbrev Script (P : Set RealTest) := List (ℝ × Letter P)

def Tests (P : Set RealTest) (D : Set (Point 2)) : Prop :=
  ∀ f, Inside D f → f ∈ closure {g : RealTest | g ∈ P ∧ Inside D g}

variable {P : Set RealTest} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}

def letter (p : Letter P) : JointField.Letter 2 (Fin 2) :=
  (p.1, JointField.complexify p.2.val)

def word (u : List (Letter P)) : Word 2 (Fin 2) := u.map letter

def state (J : JointField 2 E (Fin 2)) (u : List (Letter P)) : J.domain :=
  J.word (word u) J.vacuum

def vector (J : JointField 2 E (Fin 2)) (u : List (Letter P)) : E := (state J u).val

def iterate (J : JointField 2 E (Fin 2)) (p : Letter P) (u : List (Letter P)) (n : ℕ) :=
  vector J (List.replicate n p ++ u)

def coeff (t : ℝ) (n : ℕ) := ((t : ℂ) * I) ^ n / (n.factorial : ℂ)

def monomial : Script P → ℕ → List (Letter P)
  | [], _ => []
  | a :: w, k =>
    List.replicate (Nat.unpair k).1 a.2 ++ monomial w (Nat.unpair k).2

def weight : Script P → ℕ → ℂ
  | [], n => if n = 0 then 1 else 0
  | a :: w, k => coeff a.1 (Nat.unpair k).1 * weight w (Nat.unpair k).2

theorem state_cons (p : Letter P) (u : List (Letter P)) :
    state J (p :: u) = field J p.1 p.2.val (state J u) := by
  simp only [state, word, JointField.word, List.map_cons, List.prod_cons]
  rfl

theorem word_reverse (had : ∀ a, J.adjoint a = a) (u : List (Letter P)) :
    J.starWord (word u) = word u.reverse := by
  have h (f : RealTest) : JointField.conjugate (JointField.complexify f) =
      JointField.complexify f := SchwartzMap.ext fun _ => Complex.conj_ofReal _
  simp only [word, JointField.starWord, ← List.map_reverse, List.map_map,
    Function.comp_def, letter, had, h]
  rfl

theorem word_local {D : Set (Point 2)} {u : List (Letter P)}
    (h : ∀ p ∈ u, Inside D p.2.val) : JointField.IsLocalWord D (word u) := by
  intro b hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  exact ⟨(h p hp).1.comp_left Complex.ofReal_zero,
    (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero _).trans (h p hp).2⟩

theorem monomial_local {D : Set (Point 2)} {w : Script P}
    (h : ∀ a ∈ w, Inside D a.2.2.val) (n : ℕ) :
    JointField.IsLocalWord D (word (monomial w n)) := by
  apply word_local
  induction w generalizing n with
  | nil => simp [monomial]
  | cons a w ih =>
    intro p hp
    rw [monomial, List.mem_append] at hp
    rcases hp with hp | hp
    · have he := (List.mem_replicate.mp hp).2
      subst p
      exact h a List.mem_cons_self
    · exact ih (fun b hb => h b (List.mem_cons_of_mem a hb)) _ p hp

theorem monomial_pair (a : ℝ × Letter P) (w : Script P) (m n : ℕ) :
    monomial (a :: w) (Nat.pair m n) = List.replicate m a.2 ++ monomial w n := by
  simp only [monomial, Nat.unpair_pair]

theorem weight_pair (a : ℝ × Letter P) (w : Script P) (m n : ℕ) :
    weight (a :: w) (Nat.pair m n) = coeff a.1 m * weight w n := by
  simp only [weight, Nat.unpair_pair]

/-- Uniform subfactorial growth on each finite table, expressed with
scalar vacuum distributions alone. -/
def Growth (W : JointDistribution 2 (Fin 2)) (P : Set RealTest) : Prop :=
  ∀ F : Set (Letter P), F.Finite → ∃ C s : ℝ, 0 < C ∧ 0 ≤ s ∧ s < 1 ∧
    ∀ u : List (Letter P), (∀ p ∈ u, p ∈ F) →
      Real.sqrt (pairing W (word u) (word u)).re ≤
        C ^ u.length * (u.length.factorial : ℝ) ^ s

def Series (J : JointField 2 E (Fin 2)) (P : Set RealTest) : Prop :=
  ∀ (w : Script P) (u : List (Letter P)),
    Summable (fun n => ‖weight w n • vector J (monomial w n ++ u)‖) ∧
    Summable (fun n => ‖conj (weight w n) • vector J ((monomial w n).reverse ++ u)‖)

theorem Series.single (h : Series J P) (p : Letter P) (u : List (Letter P))
    (m : ℕ) (z : ℂ) :
    Summable (fun n : ℕ => ‖(z ^ n / (n.factorial : ℂ)) • iterate J p u (n+m)‖) := by
  have hi : Function.Injective (fun n => Nat.pair n 0) := by
    intro j k h
    simpa only [Nat.unpair_pair, Prod.mk.injEq, and_true] using congrArg Nat.unpair h
  have hs := (h [(‖z‖, p)] (List.replicate m p ++ u)).1.comp_injective hi
  refine hs.congr fun n => ?_
  simp only [Function.comp_apply, Nat.unpair_pair, weight, ite_true, mul_one,
    monomial, List.append_nil, iterate, List.replicate_add, List.append_assoc, coeff, norm_smul,
    norm_div, norm_pow, norm_mul, norm_I, norm_one, norm_real, Real.norm_of_nonneg (norm_nonneg z)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire
end
