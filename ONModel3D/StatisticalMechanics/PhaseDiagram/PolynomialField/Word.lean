module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Feature
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Word coordinates for the finite tensor layers of embedding/polynomial.md,
lines 26–51. The original word occupies the first positions and the fixed
monomial fills the last d positions. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open QuantumFieldTheory.SpinField.Critical.Tail

variable {J X : Type} {d : ℕ}

def «prefix» (p : Fin d → J) (M : ℕ) : Layer.Index J M ↪ Layer.Index J (M+d) :=
  (Fin.addNatEmb (n := M) d).sigmaMap
    (β := fun n => Fin n.val → J) (β' := fun n => Fin n.val → J) fun n =>
      ⟨fun w => Fin.append w p,by
        intro v w h
        funext k
        simpa only [Fin.append_left] using congrFun h (Fin.castAdd d k)⟩

def includeWord (d M : ℕ) : Layer.Index J M ↪ Layer.Index J (M+d) :=
  (Fin.castAddEmb (n := M) d).sigmaMap
    (β := fun n => Fin n.val → J) (β' := fun n => Fin n.val → J)
    (fun _ => Function.Embedding.refl _)

@[simp] theorem prefix_degree (p : Fin d → J) (M : ℕ) (w : Layer.Index J M) :
    («prefix» p M w).1.val = w.1.val + d := rfl

@[simp] theorem includeWord_degree (d M : ℕ) (w : Layer.Index J M) :
    (includeWord d M w).1.val = w.1.val := rfl

variable [TopologicalSpace X]

theorem feature_prefix (β : ℝ) (c : J → C(X,ℝ)) (p : Fin d → J) (M : ℕ)
    (x : X) (w : Layer.Index J M) :
    Layer.feature β c (M+d) x («prefix» p M w) =
      Layer.coefficient β (w.1.val+d) * (∏ k, c (w.2 k) x) * ∏ k, c (p k) x := by
  change Layer.term β c (Fin.append w.2 p) x = _
  rw [Layer.term_apply,Fin.prod_univ_add,mul_assoc]
  simp only [Fin.append_left,Fin.append_right]

theorem feature_includeWord (β : ℝ) (c : J → C(X,ℝ)) (d M : ℕ)
    (x : X) (w : Layer.Index J M) :
    Layer.feature β c (M+d) x (includeWord d M w) = Layer.feature β c M x w := rfl

theorem ratio_mul_feature_prefix {β : ℝ} (hβ : 0 < β) (c : J → C(X,ℝ)) (p : Fin d → J)
    (M : ℕ) (x : X) (w : Layer.Index J M) :
    Layer.coefficient β w.1.val / Layer.coefficient β (w.1.val+d) *
      Layer.feature β c (M+d) x («prefix» p M w) =
      (∏ k, c (p k) x) * Layer.feature β c M x w := by
  rw [feature_prefix,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (Layer.coefficient_pos hβ _).ne',
    mul_comm _ (∏ k, c (p k) x),Layer.feature,Layer.term_apply]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
