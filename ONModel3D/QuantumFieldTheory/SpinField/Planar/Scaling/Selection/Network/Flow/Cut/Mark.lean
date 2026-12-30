module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Chain

/-! Insert an oblique complement between neighboring radial steps. An additional finite subtraction changes only the return space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

variable {E K U X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The inner column `f` includes the inverse pairing matrix. -/
structure Mark (E K : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K] where
  T : E →L[ℝ] E
  f : K →L[ℝ] E
  g : E →L[ℝ] K

namespace Mark

variable (a : Mark E K)

/-- A step with the low return removed at the input end. -/
def rest : E →L[ℝ] E := a.T * (1 - a.f.comp a.g)

/-- The endpoints are open, with exactly `n` intermediate marks. -/
def chain (n : ℕ) : E →L[ℝ] E := (a.rest^n) * a.T

theorem chain_eq (n : ℕ) :
    a.chain n = Renew.marked a.T (1-a.f.comp a.g) n := by
  unfold chain Renew.marked
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul,mul_one]
  | succ n ih =>
    rw [pow_succ,mul_assoc,show a.rest * a.T = a.T * ((1-a.f.comp a.g) * a.T) from
      mul_assoc _ _ _,← mul_assoc,ih,pow_succ,mul_assoc]

theorem rest_succ (n : ℕ) (x : E) :
    (a.rest^(n+1)) x = a.chain n x - a.chain n (a.f (a.g x)) := by
  rw [pow_succ,← map_sub]
  rfl

theorem chain_zero (x : E) : a.chain 0 x = a.T x := by
  rw [chain,pow_zero,one_mul]

variable (b : U →L[ℝ] E) (c : E →L[ℝ] U)

def feedback : Feedback E (K × U) :=
  ⟨a.rest,(a.T.comp a.f).coprod (-b),a.g.prod c⟩

theorem full_eq : (a.feedback b c).full = a.T - b.comp c := by
  apply ContinuousLinearMap.ext
  intro x
  change a.T (x - a.f (a.g x)) + (a.T (a.f (a.g x)) + -(b (c x))) = a.T x - b (c x)
  rw [map_sub]
  abel

/-- Read the marked series on the two finite column families. -/
def entries (L : E →L[ℝ] X) (n : ℕ) : K × U →L[ℝ] X :=
  (L.comp (a.chain n)).comp (a.f.coprod b)

theorem entries_left (L : E →L[ℝ] X) (n : ℕ) (x : K) :
    a.entries b L n (x,0) = L (a.chain n (a.f x)) := by
  change L (a.chain n (a.f x + b 0)) = _
  rw [map_zero,add_zero]

theorem entries_right (L : E →L[ℝ] X) (n : ℕ) (z : U) :
    a.entries b L n (a.g (b z),-z) = -L ((a.rest^(n+1)) (b z)) := by
  change L (a.chain n (a.f (a.g (b z)) + b (-z))) = _
  simp only [rest_succ,map_neg,map_add,map_sub]
  abel

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
