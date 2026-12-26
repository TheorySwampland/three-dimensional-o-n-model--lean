module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Signed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word

/-! Convert one real component at a time into the two magnetic
charges. Carry integrability with each integral equality, so the same
argument works for signed compact tests in either component. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify

open Critical Collision MeasureTheory QFTInfra.Foundation
open scoped ComplexConjugate

variable {μ η : FieldLaw 2} {D : Set (Point 2)} {T : RealTest →ₗ[ℝ] RealTest} {k : ℕ}

private noncomputable def phase (i : Fin 2) : ℂ :=
  if i = 0 then (2 : ℂ)⁻¹ else -Complex.I/2

private theorem component (ω : Field 2) (i : Fin 2) (f : RealTest) :
    (ω (componentTest i f) : ℂ) =
      phase i * magnetic ω f + conj (phase i) * conj (magnetic ω f) := by
  rw [← map_mul, Complex.add_conj]
  apply congrArg Complex.ofReal
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    norm_num [phase, magnetic] <;> ring!

private noncomputable def reading (l : Fin k → Fin 2) (f : Fin k → RealTest)
    (P N : List RealTest) (ω : Field 2) : ℂ :=
  (∏ i, (ω (componentTest (l i) (f i)) : ℂ)) *
    ((P.map (magnetic ω)).prod * conj (N.map (magnetic ω)).prod)

private theorem reading_succ (l : Fin (k+1) → Fin 2) (f : Fin (k+1) → RealTest)
    (P N : List RealTest) :
    reading l f P N = fun ω =>
      phase (l 0) * reading (l ∘ Fin.succ) (f ∘ Fin.succ) (f 0 :: P) N ω +
      conj (phase (l 0)) * reading (l ∘ Fin.succ) (f ∘ Fin.succ) P (f 0 :: N) ω := by
  funext ω
  unfold reading
  rw [Fin.prod_univ_succ, component ω (l 0) (f 0)]
  simp only [Function.comp_apply, List.map_cons, List.prod_cons, map_mul]
  ring

private def Paired (μ η : FieldLaw 2) (u v : Field 2 → ℂ) : Prop :=
  Integrable u μ.toMeasure ∧ Integrable v η.toMeasure ∧
    (∫ ω, u ω ∂μ.toMeasure) = ∫ ω, v ω ∂η.toMeasure

private theorem Paired.combine {u v p q : Field 2 → ℂ} (hu : Paired μ η u v)
    (hp : Paired μ η p q) (a b : ℂ) :
    Paired μ η (fun ω => a * u ω + b * p ω) (fun ω => a * v ω + b * q ω) := by
  refine ⟨(hu.1.const_mul a).add (hp.1.const_mul b),
    (hu.2.1.const_mul a).add (hp.2.1.const_mul b), ?_⟩
  rw [integral_add (hu.1.const_mul a) (hp.1.const_mul b),
    integral_add (hu.2.1.const_mul a) (hp.2.1.const_mul b)]
  simp only [integral_const_mul, hu.2.2, hp.2.2]

private theorem paired_reading (he : Words μ η D T) (hm : RegularLaw μ) (hn : RegularLaw η)
    (ho : IsOpen D) (l : Fin k → Fin 2) (f : Fin k → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ D)
    (P N : List RealTest) (hp : ∀ g ∈ P, HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ D)
    (hq : ∀ g ∈ N, HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ D) :
    Paired μ η (reading l f P N) (reading l (T ∘ f) (P.map T) (N.map T)) := by
  induction k generalizing P N with
  | zero =>
    unfold reading
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact ⟨integrable_word hm.products P N, integrable_word hn.products _ _,
      he.signed hm hn ho P N hp hq⟩
  | succ k ih =>
    have ht := ih (l ∘ Fin.succ) (f ∘ Fin.succ) (fun i => hf i.succ)
    have ha := ht (f 0 :: P) N (List.forall_mem_cons.mpr ⟨hf 0,hp⟩) hq
    have hb := ht P (f 0 :: N) hp (List.forall_mem_cons.mpr ⟨hf 0,hq⟩)
    rw [reading_succ, reading_succ]
    exact ha.combine hb _ _

theorem Words.real (he : Words μ η D T) (hm : RegularLaw μ) (hn : RegularLaw η)
    (ho : IsOpen D) (l : Fin k → Fin 2) (f : Fin k → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ D) :
    mixedMoment μ (fun i => componentTest (l i) (f i)) =
      mixedMoment η (fun i => componentTest (l i) (T (f i))) := by
  have h := (paired_reading he hm hn ho l f hf [] [] (by simp) (by simp)).2.2
  apply Complex.ofReal_injective
  simpa only [mixedMoment, ← integral_complex_ofReal, Complex.ofReal_prod, reading,
    Function.comp_apply, List.map_nil, List.prod_nil, map_one, mul_one] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify
