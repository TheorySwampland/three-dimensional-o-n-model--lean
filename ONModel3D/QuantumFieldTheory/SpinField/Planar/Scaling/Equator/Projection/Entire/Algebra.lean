module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Expansion
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Joint Taylor approximation of a pulse product and its adjoint

For the original operator, sum first over the leftmost inserted
power. For its adjoint, sum that same power last. Absolute summability
makes both orders valid, with exactly matching finite truncations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.System

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Complex
open scoped ComplexConjugate Pointwise

variable {P : Set RealTest} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {J : JointField 2 E (Fin 2)} (S : System J P)

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem regroup {v g : ℕ → E} {x : E} (e : ℕ × ℕ ≃ ℕ)
    (hv : Summable v) (hg : HasSum g x) (h : ∀ n, HasSum (fun m => v (e (n,m))) (g n)) :
    HasSum v x := by
  have he := ((e.hasSum_iff.mpr hv.hasSum).prod_fiberwise h).unique hg
  exact he ▸ hv.hasSum

def evaluate : Script P → E →L[ℂ] E
  | [] => 1
  | a :: w => S.pulse a.2 a.1 * evaluate w

theorem evaluate_append (w v : Script P) : S.evaluate (w ++ v) = S.evaluate w * S.evaluate v := by
  induction w with
  | nil => simp [evaluate]
  | cons a w ih => rw [List.cons_append, evaluate, evaluate, ih, mul_assoc]

theorem ordered_sum (w : Script P) (u : List (Letter P)) :
    HasSum (fun n => weight w n • vector J (monomial w n ++ u))
      (S.evaluate w (vector J u)) := by
  induction w with
  | nil =>
    rw [evaluate, one_apply_eq_self]
    refine (hasSum_ite_eq (0:ℕ) (vector J u)).congr_fun fun n => ?_
    by_cases hn : n = 0 <;> simp [monomial, weight, hn]
  | cons a w ih =>
    rw [evaluate, mul_apply_eq_comp]
    refine regroup ((Equiv.prodComm ℕ ℕ).trans Nat.pairEquiv)
      (S.series (a :: w) u).1.of_norm (ih.mapL (S.pulse a.2 a.1)) fun n => ?_
    change HasSum (fun m => weight (a :: w) (Nat.pair m n) •
      vector J (monomial (a :: w) (Nat.pair m n) ++ u))
      (S.pulse a.2 a.1 (weight w n • vector J (monomial w n ++ u)))
    rw [map_smul]
    refine ((S.pulse_sum a.2 (monomial w n ++ u) a.1).const_smul (weight w n)).congr_fun ?_
    intro m
    rw [weight_pair, monomial_pair, List.append_assoc, mul_comm, mul_smul]
    rfl

theorem reversed_sum (w : Script P) (u : List (Letter P)) :
    HasSum (fun n => conj (weight w n) • vector J ((monomial w n).reverse ++ u))
      (star (S.evaluate w) (vector J u)) := by
  induction w generalizing u with
  | nil =>
    rw [evaluate, star_one, one_apply_eq_self]
    refine (hasSum_ite_eq (0:ℕ) (vector J u)).congr_fun fun n => ?_
    by_cases hn : n = 0 <;> simp [monomial, weight, hn]
  | cons a w ih =>
    rw [evaluate, star_mul, S.pulse_star, mul_apply_eq_comp]
    refine regroup Nat.pairEquiv (S.series (a :: w) u).2.of_norm
      ((S.pulse_sum a.2 u (-a.1)).mapL (star (S.evaluate w))) fun m => ?_
    change HasSum (fun n => conj (weight (a :: w) (Nat.pair m n)) •
      vector J ((monomial (a :: w) (Nat.pair m n)).reverse ++ u))
      (star (S.evaluate w) (coeff (-a.1) m • iterate J a.2 u m))
    rw [map_smul]
    refine ((ih (List.replicate m a.2 ++ u)).const_smul (coeff (-a.1) m)).congr_fun ?_
    intro n
    rw [weight_pair, monomial_pair, List.reverse_append, List.reverse_replicate,
      List.append_assoc, map_mul, conj_coeff, mul_smul]

theorem expansion {D : Set (Point 2)} (w : Script P)
    (hw : ∀ a ∈ w, Inside D a.2.2.val) : Expands J D (S.evaluate w) := by
  refine ⟨fun n => word (monomial w n), weight w, monomial_local hw, ?_, ?_⟩
  · simpa only [List.append_nil] using! S.ordered_sum w []
  · simp only [word_reverse S.adjoint]
    simpa only [List.append_nil] using! S.reversed_sum w []

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.System
end

/-!
## Spacelike locality of the exponentials

Move one letter across the series, then all powers of that letter.
Both identities are tested on the dense family of analytic words.
No statement about an invariant domain for the exponentials is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.System

open Critical QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom Complex
open scoped InnerProductSpace

variable {P : Set RealTest} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {J : JointField 2 E (Fin 2)} (S : System J P)
    {p q : Letter P}
    (hc : ∀ x : J.domain, field J p.1 p.2.val (field J q.1 q.2.val x) =
      field J q.1 q.2.val (field J p.1 p.2.val x))

include hc

omit [CompleteSpace E] in
private theorem power_commute (u : List (Letter P)) (n : ℕ) :
    state J (List.replicate n p ++ q :: u) =
      field J q.1 q.2.val (state J (List.replicate n p ++ u)) := by
  induction n with
  | zero => exact state_cons _ _
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, state_cons]
    rw [ih, hc]

include S

private theorem pass (t : ℝ) (u v : List (Letter P)) :
    ⟪vector J (q :: u), S.pulse p t (vector J v)⟫_ℂ =
      ⟪vector J u, S.pulse p t (vector J (q :: v))⟫_ℂ := by
  have h₁ := (S.pulse_sum p v t).mapL (innerSL ℂ (vector J (q :: u)))
  have h₂ := (S.pulse_sum p (q :: v) t).mapL (innerSL ℂ (vector J u))
  refine h₁.unique (h₂.congr_fun fun n => ?_)
  simp only [innerSL_apply_apply, inner_smul_right, iterate, vector]
  rw [state_cons, power_commute hc, S.symmetric]

private theorem pass_power (t : ℝ) (u v : List (Letter P)) (n : ℕ) :
    ⟪iterate J q u n, S.pulse p t (vector J v)⟫_ℂ =
      ⟪vector J u, S.pulse p t (iterate J q v n)⟫_ℂ := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [iterate, List.replicate_succ, List.cons_append, S.pass hc]
    refine (ih (q :: v)).trans ?_
    simp only [iterate, List.replicate_succ', List.append_assoc, List.singleton_append]

theorem pulse_commute (s t : ℝ) :
    S.pulse p t * S.pulse q s = S.pulse q s * S.pulse p t := by
  apply ContinuousLinearMap.ext_on S.total
  rintro _ ⟨u, rfl⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  suffices h : innerSLFlip ℂ (S.pulse p t (S.pulse q s (vector J u))) =
      innerSLFlip ℂ (S.pulse q s (S.pulse p t (vector J u))) from
    ext_inner_left ℂ fun x => DFunLike.congr_fun h x
  refine ContinuousLinearMap.ext_on S.total ?_
  rintro _ ⟨v, rfl⟩
  change ⟪vector J v, S.pulse p t (S.pulse q s (vector J u))⟫_ℂ =
    ⟪vector J v, S.pulse q s (S.pulse p t (vector J u))⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left (S.pulse q s),
    ← ContinuousLinearMap.star_eq_adjoint, S.pulse_star]
  have h₁ := ((S.pulse_sum q u s).mapL (S.pulse p t)).mapL (innerSL ℂ (vector J v))
  have h₂ := (S.pulse_sum q v (-s)).mapL (innerSLFlip ℂ (S.pulse p t (vector J u)))
  refine h₁.unique (h₂.congr_fun fun n => ?_)
  change ⟪vector J v, S.pulse p t (coeff s n • iterate J q u n)⟫_ℂ =
    ⟪coeff (-s) n • iterate J q v n, S.pulse p t (vector J u)⟫_ℂ
  rw [map_smul, inner_smul_right, inner_smul_left, conj_coeff, neg_neg, S.pass_power hc]

omit hc in
theorem spacelike (hl : J.IsLocal)
    (hsep : ∀ x ∈ tsupport ⇑p.2.val, ∀ y ∈ tsupport ⇑q.2.val, Spacelike (x - y))
    (s t : ℝ) : S.pulse p t * S.pulse q s = S.pulse q s * S.pulse p t := by
  apply S.pulse_commute
  apply hl
  exact fun x hx y hy => hsep x
    (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero _ hx)
    y (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero _ hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.System
end

/-!
## The algebra generated by local real magnetic exponentials

Both signs of every time parameter occur. Its commutant therefore
contains all pulses supported in a spacelike exterior, and every
generator product admits a simultaneous Hermitian approximation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.System

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Pointwise

variable {P : Set RealTest} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {J : JointField 2 E (Fin 2)} (S : System J P)
    {D V : Set (Point 2)}

def generators (D : Set (Point 2)) : Set (E →L[ℂ] E) :=
  {A | ∃ p : Letter P, Inside D p.2.val ∧ ∃ t, A = S.pulse p t}

def algebra (D : Set (Point 2)) : VonNeumannAlgebra E where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (S.generators D) : Set (E →L[ℂ] E))
  centralizer_centralizer' := by simp

theorem closed_star : star (S.generators D) ⊆ S.generators D := by
  intro A hA
  obtain ⟨p, hp, t, he⟩ := Set.mem_star.mp hA
  exact ⟨p, hp, -t, by rw [← S.pulse_star, ← he, star_star]⟩

theorem algebra_eq (D : Set (Point 2)) :
    (S.algebra D : Set (E →L[ℂ] E)) = (S.generators D).centralizer.centralizer := by
  rw [algebra, VonNeumannAlgebra.coe_mk, StarSubalgebra.coe_centralizer_centralizer,
    Set.union_eq_self_of_subset_right S.closed_star]

theorem pulse_mem {p : Letter P} (hp : Inside D p.2.val) (t : ℝ) :
    S.pulse p t ∈ S.algebra D := by
  rw [← SetLike.mem_coe, S.algebra_eq]
  exact fun _ h => (h _ (show S.pulse p t ∈ S.generators D from ⟨p,hp,t,rfl⟩)).symm

theorem exterior_mem (hl : J.IsLocal) (hv : V ⊆ exterior D)
    {p : Letter P} (hp : Inside V p.2.val) (t : ℝ) : S.pulse p t ∈ (S.algebra D).commutant := by
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant, S.algebra_eq,
    Set.centralizer_centralizer_centralizer]
  rintro _ ⟨q, hq, s, rfl⟩
  exact S.spacelike hl (fun x hx y hy => hv (hp.2 hy) x (hq.2 hx)) t s

private theorem product_form {A : E →L[ℂ] E} (hA : A ∈ Submonoid.closure (S.generators D)) :
    ∃ w : Script P, (∀ a ∈ w, Inside D a.2.2.val) ∧ A = S.evaluate w := by
  induction hA using Submonoid.closure_induction with
  | mem A hA =>
    obtain ⟨p, hp, t, rfl⟩ := hA
    exact ⟨[(t,p)], by simpa using hp, by simp [evaluate]⟩
  | one => exact ⟨[], by simp, rfl⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨w,hw,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    exact ⟨w ++ v, fun _ h => (List.mem_append.mp h).elim (hw _) (hv _),
      (S.evaluate_append w v).symm⟩

theorem expands (A : E →L[ℂ] E)
    (hA : A ∈ Submonoid.closure (S.generators D ∪ star (S.generators D))) :
    Expands J D A := by
  rw [Set.union_eq_self_of_subset_right S.closed_star] at hA
  obtain ⟨w,hw,rfl⟩ := S.product_form hA
  exact S.expansion w hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.System
end
