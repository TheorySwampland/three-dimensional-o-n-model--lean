module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Internal signed permutations multiply the complex magnetic field
by a phase and may conjugate it. Neutrality and reality therefore
leave the entire charged table, and hence regularity, unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Orbit

open MeasureTheory Critical Collision
open Recovery.Letter.Restart.Symmetry (Signed spin_component)
open Meet.Restart.Tagged.Omit (internal transform)
open FirstZero (RegularLaw table)
open scoped ComplexConjugate

variable {μ : FieldLaw 2} (g : Signed (Fin 2))

def field (ω : Field 2) := ω.comp (internal g)

theorem measurable_field : Measurable (field g) :=
  ((internal g).precomp ℝ).continuous.measurable

theorem component (ω : Field 2) (i : Fin 2) (f : RealTest) :
    field g ω (componentTest i f) = g.sign i * ω (componentTest (g.perm i) f) := by
  have ht : internal g (componentTest (N := 2) i f) =
      g.sign i • componentTest (N := 2) (g.perm i) f :=
    SchwartzMap.ext fun x => spin_component g i f x
  change ω (internal g (componentTest (N := 2) i f)) = _
  rw [ht,map_smul,smul_eq_mul]

def twist (b : Bool) (z : ℂ) := if b then conj z else z

theorem phase :
    ∃ (a : ℂ) (b : Bool), a * conj a = 1 ∧
      ∀ ω f, magnetic (field g ω) f = a * twist b (magnetic ω f) := by
  have hs (i : Fin 2) : g.sign i = 1 ∨ g.sign i = -1 := by
    unfold Signed.sign
    split <;> simp
  have hp : (g.perm 0 = 0 ∧ g.perm 1 = 1) ∨ (g.perm 0 = 1 ∧ g.perm 1 = 0) := by
    have hn := g.perm.injective.ne (show (0:Fin 2) ≠ 1 by decide)
    omega
  rcases hp with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;>
    rcases hs 0 with he | he <;> rcases hs 1 with hf | hf
  refine ⟨1,false,by simp,?_⟩
  rotate_left
  refine ⟨1,true,by simp,?_⟩
  rotate_left
  refine ⟨-1,true,by simp,?_⟩
  rotate_left
  refine ⟨-1,false,by simp,?_⟩
  rotate_left
  refine ⟨Complex.I,true,by simp,?_⟩
  rotate_left
  refine ⟨-Complex.I,false,by simp,?_⟩
  rotate_left
  refine ⟨Complex.I,false,by simp,?_⟩
  rotate_left
  refine ⟨-Complex.I,true,by simp,?_⟩
  rotate_left
  all_goals
    intro ω f
    unfold magnetic
    erw [component g ω 0 f,component g ω 1 f]
    apply Complex.ext <;>
      simp [twist,h₀,h₁,he,hf,Complex.mul_re,Complex.mul_im] <;> rfl

theorem moment_field (p n : List RealTest) {a : ℂ} {b : Bool}
    (h : ∀ ω f, magnetic (field g ω) f = a * twist b (magnetic ω f)) :
    moment (μ.map (field g)) p n = (a^p.length * conj a^n.length) * twist b (moment μ p n) := by
  have ht (ω) (f : List RealTest) : (f.map (magnetic (field g ω))).prod =
      a^f.length * twist b (f.map (magnetic ω)).prod := by
    induction f with
    | nil => simp [twist]
    | cons x f ih =>
      rw [List.map_cons,List.prod_cons,h,ih,List.length_cons,pow_succ',List.map_cons,List.prod_cons]
      cases b <;> simp [twist] <;> ring
  rw [moment,ProbabilityMeasure.toMeasure_map,integral_map
    (measurable_field g).aemeasurable (Collision.continuous_word _ _).aestronglyMeasurable]
  cases b
  · simp only [twist,Bool.false_eq_true,ite_false,moment]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω => by
      simp only [ht,twist,Bool.false_eq_true,ite_false,map_mul,map_pow]; ring)
  simp only [twist,ite_true,moment]
  rw [← integral_conj,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω => by
    simp only [ht,twist,ite_true,map_mul,map_pow]; ring)

theorem regular (hm : RegularLaw μ) : RegularLaw (μ.map (field g)) := by
  obtain ⟨a,b,ha,h⟩ := phase g
  have he : table (μ.map (field g)) = table μ := by
    funext p n
    rw [table,moment_field g _ _ h,List.length_map,List.length_map]
    change _ * twist b (table μ p n) = _
    by_cases hp : p.length = n.length
    · rw [hp,← mul_pow,ha,one_pow,one_mul]
      have hr := hm.stable.symmetric.real p n
      rw [hr]
      simp [twist]
    rw [hm.stable.symmetric.neutral p n hp]
    simp [twist]
  refine ⟨?_,he.symm ▸ hm.stable⟩
  intro n f
  rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure
    ((continuous_finsetProd Finset.univ fun i _ => continuous_eval_const (f i)).aestronglyMeasurable)
    (measurable_field g).aemeasurable]
  exact hm.products n (fun i => internal g (f i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Orbit
end
