module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Expectation

/-! A finite family of likelihoods and a reference law. For the fresh high-frequency
test the reference is its marginal law. For the older binary observations it is the
product of their individual marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information

structure Channel (Ω κ : Type) [TopologicalSpace Ω] [Fintype κ] where
  prob : κ → Ω → ℝ
  cont : ∀ i, Continuous (prob i)
  pos : ∀ i x, 0 < prob i x
  total : ∀ x, ∑ i, prob i x = 1
  ref : κ → ℝ
  ref_pos : ∀ i, 0 < ref i
  ref_sum : ∑ i, ref i = 1

namespace Channel

variable {Ω κ ι δ : Type} [TopologicalSpace Ω] [Fintype κ] [Fintype ι] [Fintype δ]
  (C : Channel Ω κ) (D : Channel Ω ι) (B : Channel Ω δ)
  (E : Expectation Ω) {F : Ω → ℝ}

/-- Outcome probability at the current posterior. -/
def mass (i : κ) : ℝ := E (C.prob i)

def lawAt (i : κ) : Expectation Ω := E.tilt (C.prob i) (C.cont i) (C.pos i)

/-- Posterior mean square for a signal, usually centered at its original mean. -/
def gain (F : Ω → ℝ) : ℝ := ∑ i, C.mass E i * (C.lawAt E i F) ^ 2

/-- Relative entropy of the current outcome distribution against the reference. -/
def entropy : ℝ := ∑ i, C.mass E i * Real.log (C.mass E i / C.ref i)

theorem mass_pos (i : κ) : 0 < C.mass E i := E.pos (C.cont i) (C.pos i)

theorem mass_sum : ∑ i, C.mass E i = 1 := by
  rw [show ∑ i, C.mass E i = ∑ i, E (C.prob i) from rfl, ← E.sum _ C.cont]
  simp only [C.total, E.const]

theorem mass_mul (i : κ) (F : Ω → ℝ) :
    C.mass E i * C.lawAt E i F = E (fun x => C.prob i x * F x) :=
  mul_div_cancel₀ _ (C.mass_pos E i).ne'

theorem average (hF : Continuous F) :
    ∑ i, C.mass E i * C.lawAt E i F = E F := by
  simp only [mass_mul]
  rw [← E.sum _ (f := fun i x => C.prob i x * F x) (fun i => (C.cont i).mul hF)]
  simp only [← Finset.sum_mul, C.total, one_mul]

theorem gain_nonneg (F : Ω → ℝ) : 0 ≤ C.gain E F :=
  Finset.sum_nonneg fun i _ => mul_nonneg (C.mass_pos E i).le (sq_nonneg _)

theorem le_gain (hF : Continuous F) : E F ^ 2 ≤ C.gain E F := by
  have h := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    mul_nonneg (C.mass_pos E i).le (sq_nonneg (C.lawAt E i F - E F))
  have he (i : κ) : C.mass E i * (C.lawAt E i F - E F) ^ 2 =
      C.mass E i * C.lawAt E i F ^ 2 - 2 * E F * (C.mass E i * C.lawAt E i F) +
        E F ^ 2 * C.mass E i := by ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    C.average E hF, C.mass_sum E, mul_one] at h
  unfold gain
  linarith

theorem gain_le (hF : Continuous F) : C.gain E F ≤ E (fun x => F x ^ 2) := by
  refine le_trans ?_ (C.average E (F := fun x => F x ^ 2) (hF.pow 2)).le
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((C.lawAt E i).square hF)
    (C.mass_pos E i).le

/-- Use the current marginal as reference without changing any prediction. -/
def rebase : Channel Ω κ where
  prob := C.prob
  cont := C.cont
  pos := C.pos
  total := C.total
  ref := C.mass E
  ref_pos := C.mass_pos E
  ref_sum := C.mass_sum E

theorem entropy_rebase : (C.rebase E).entropy E = 0 := by
  have h (i : κ) : (C.rebase E).mass E i = C.mass E i := rfl
  simp only [entropy, h, show (C.rebase E).ref = C.mass E from rfl,
    div_self (C.mass_pos E _).ne', Real.log_one, mul_zero, Finset.sum_const_zero]

/-- Two experiments independent conditional on the spins. -/
def tensor : Channel Ω (κ × ι) where
  prob i x := C.prob i.1 x * D.prob i.2 x
  cont i := (C.cont _).mul (D.cont _)
  pos i x := mul_pos (C.pos _ x) (D.pos _ x)
  total x := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, D.total, mul_one, C.total]
  ref i := C.ref i.1 * D.ref i.2
  ref_pos i := mul_pos (C.ref_pos _) (D.ref_pos _)
  ref_sum := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, D.ref_sum, mul_one, C.ref_sum]

theorem tensor_mass (i : κ) (j : ι) :
    (C.tensor D).mass E (i, j) = C.mass E i * D.mass (C.lawAt E i) j :=
  (C.mass_mul E i (D.prob j)).symm

theorem tensor_lawAt (i : κ) (j : ι) (F : Ω → ℝ) :
    (C.tensor D).lawAt E (i, j) F = D.lawAt (C.lawAt E i) j F := by
  apply mul_left_cancel₀ ((C.tensor D).mass_pos E (i, j)).ne'
  rw [mass_mul, tensor_mass, mul_assoc, D.mass_mul, C.mass_mul]
  simp only [tensor, mul_assoc]

theorem tensor_gain (F : Ω → ℝ) :
    (C.tensor D).gain E F = ∑ i, C.mass E i * D.gain (C.lawAt E i) F := by
  simp only [gain, Fintype.sum_prod_type, tensor_mass, tensor_lawAt, mul_assoc, Finset.mul_sum]

theorem gain_tensor_le (hF : Continuous F) : C.gain E F ≤ (C.tensor D).gain E F := by
  rw [tensor_gain]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (D.le_gain _ hF) (C.mass_pos E i).le

/-- A single deterministic outcome. -/
def trivial (Ω : Type) [TopologicalSpace Ω] : Channel Ω Unit where
  prob _ _ := 1
  cont _ := continuous_const
  pos _ _ := one_pos
  total _ := by simp
  ref _ := 1
  ref_pos _ := one_pos
  ref_sum := by simp

theorem trivial_gain (F : Ω → ℝ) : (trivial Ω).gain E F = E F ^ 2 := by
  simp only [gain, Fintype.sum_unique, mass, lawAt, trivial, Expectation.tilt,
    one_mul, E.const, div_one]

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information
end
