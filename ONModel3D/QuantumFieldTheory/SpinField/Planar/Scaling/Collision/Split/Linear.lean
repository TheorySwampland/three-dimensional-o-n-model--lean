module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal

/-! Exchange of the two windows and continuity in two independent
scalar perturbations. Each step expands one real insertion, so the
continuity statement uses no positivity or support restrictions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem Input.moment_symm (h : Input ν S z μ Δ) {P N : List RealTest}
    (hp : Windows P) (hn : Windows N) : moment μ P N = moment μ N P := by
  rw [h.moment_real hp hn,moment_re_comm]
  exact (h.moment_real hn hp).symm

theorem repeated_comm (μ : FieldLaw 2) (k : ℕ) (f g : RealTest) :
    repeated μ k f g = repeated μ k g f :=
  moment_re_comm μ _ _

private theorem continuous_append {T : Type} [TopologicalSpace T] (h : HasProducts μ)
    {a : T → ℝ} (ha : Continuous a) (f u : RealTest) {N : T → List RealTest}
    (hN : ∀ P, Continuous fun t => moment μ P (N t)) (k : ℕ) (P : List RealTest) :
    Continuous (fun t => moment μ (List.replicate k (f + a t • u) ++ P) (N t)) := by
  induction k generalizing P with
  | zero => exact hN P
  | succ k ih =>
    refine ((ih (f::P)).add ((Complex.continuous_ofReal.comp ha).mul (ih (u::P)))).congr ?_
    intro t
    simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,List.replicate_succ,List.cons_append,
      moment_add_left h,moment_smul_left,moment_perm_left μ List.perm_middle]

theorem continuous_repeated_add_smul (h : HasProducts μ) (k : ℕ) (f u g v : RealTest) :
    Continuous (fun p : ℝ × ℝ => repeated μ k (f + p.1 • u) (g + p.2 • v)) := by
  have hg (P : List RealTest) :
      Continuous (fun p : ℝ × ℝ => moment μ P (List.replicate k (g + p.2 • v))) := by
    have hv := continuous_append (T := ℝ × ℝ) h continuous_snd g v (N := fun _ => P)
      (fun _ => continuous_const) k []
    refine (Complex.continuous_conj.comp hv).congr ?_
    intro p
    simp only [Function.comp_apply,List.append_nil,← moment_swap]
  have hf := continuous_append h continuous_fst f u hg k []
  simpa only [Function.comp_def,List.append_nil,repeated] using Complex.continuous_re.comp hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
