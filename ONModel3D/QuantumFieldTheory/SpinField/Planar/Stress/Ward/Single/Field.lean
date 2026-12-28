module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Special
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Invariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection

/-! Local flux identities need the smooth, conserved single-stress sector.
No reflection pairing for more than one stress is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

open Fixed.Construction.Response (transpose_integrable integrable_weight)

structure Fields (G : ScalarStressKernel 2 (Fin 2)) : Prop where
  smooth : Conservation.Smooth G
  stress : G.IsConservedTraceless

variable {n : ℕ} {x : Point 2} {y : Config 2 n} {g : Point 2 → ℝ}

theorem Fields.entry_smooth (hg : Fields G) (l : Fin n → Fin 2)
    (hxy : Function.Injective (Fin.cons x y)) (a b : Fin 3) :
    ContDiffAt ℝ ∞ (entry G l y a b) x := by
  have hm : ContDiff ℝ ∞ (fun p : Point 2 => (Fin.cons p y : Config 2 (n+1))) := by
    refine contDiff_pi.mpr fun j => ?_
    cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact contDiff_id
    exact contDiff_const
  exact ((hg.smooth _ (Fin.cons (.inr (Matrix.single a b 1)) (.inl ∘ l))).contDiffAt
    ((Fixed.Construction.isOpen_injective_config _).mem_nhds hxy)).comp x hm.contDiffAt

def current (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (y : Config 2 n) (V : Point 2 → Point 2) (a : Fin 3) (x : Point 2) : ℝ :=
  ∑ b : Fin 3, entry G l y a b x * V x b

def localCharge (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (y : Config 2 n) (V : Point 2 → Point 2) (g : Point 2 → ℝ) : ℝ :=
  ∫ x, ∑ a : Fin 3, current G l y V a x * fderiv ℝ g x (axis a)

variable {V : Point 2 → Point 2}

theorem Fields.current_smooth (hg : Fields G) (l : Fin n → Fin 2)
    (hxy : Function.Injective (Fin.cons x y)) (hV : ContDiff ℝ ∞ V) (a : Fin 3) :
    ContDiffAt ℝ ∞ (current G l y V a) x := by
  unfold current
  exact ContDiffAt.sum fun b _ => (hg.entry_smooth l hxy a b).mul
    ((contDiff_apply ℝ _ b).comp hV).contDiffAt

/-- The symmetric derivative is scalar, pointwise. -/
def Killing (V : Point 2 → Point 2) : Prop :=
  ∀ x, ∃ d : ℝ, ∀ a b, jac V x a b + jac V x b a = if a = b then d else 0

theorem Killing.special (j : Fin 3) : Killing (fun z => specialField z j) := by
  intro z
  refine ⟨4*z j, fun a b => ?_⟩
  simp only [jac_special, eq_comm (a := b) (b := a)]
  simp only [specialFrame, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  split_ifs <;> ring

theorem Fields.contraction (hg : Fields G) (l : Fin n → Fin 2)
    (hxy : Function.Injective (Fin.cons x y)) (hk : Killing V) :
    ∑ a, ∑ b, entry G l y a b x * jac V x b a = 0 := by
  obtain ⟨d,hd⟩ := hk x
  have hs : (∑ a, ∑ b, entry G l y a b x * jac V x b a) =
      ∑ a, ∑ b, entry G l y a b x * jac V x a b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [entry_symm hg.stress l hxy b a]
  have he : (∑ a, ∑ b, entry G l y a b x * (jac V x a b + jac V x b a)) = 0 := by
    simp only [hd, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.sum_mul, entry_trace hg.stress l hxy, zero_mul]
  simp only [mul_add, Finset.sum_add_distrib] at he
  linarith only [he,hs]

theorem Fields.current_closed (hg : Fields G) (l : Fin n → Fin 2)
    (hxy : Function.Injective (Fin.cons x y)) (hV : ContDiff ℝ ∞ V) (hk : Killing V) :
    ∑ a, fderiv ℝ (current G l y V a) x (axis a) = 0 := by
  have hd (a b) := (hg.entry_smooth l hxy a b).differentiableAt (by simp)
  have hv (b : Fin 3) : DifferentiableAt ℝ (fun z => V z b) x :=
    ((contDiff_apply ℝ _ b).comp hV).differentiable (by simp) x
  have he (a : Fin 3) :
      fderiv ℝ (current G l y V a) x (axis a) =
        ∑ b, (entry G l y a b x * jac V x b a +
          V x b * fderiv ℝ (entry G l y a b) x (Pi.single a 1)) := by
    unfold current
    rw [fderiv_fun_sum (A := fun b z => entry G l y a b z * V z b)
      (fun b _ => (hd a b).mul (hv b)), sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [fderiv_fun_mul (hd a b) (hv b), add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    rfl
  simp only [he, Finset.sum_add_distrib, hg.contraction l hxy hk, zero_add]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, entry_divergence hg.stress l hxy, mul_zero,
    Finset.sum_const_zero]

theorem Fields.local_zero (hg : Fields G) (l : Fin n → Fin 2)
    (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hh : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : ∀ z ∈ tsupport g, Function.Injective (Fin.cons z y)) :
    localCharge G l y V g = 0 := by
  have ht (a : Fin 3) := transpose_integrable (F := current G l y V a)
    (axis a) hh hc (fun z hz => hg.current_smooth l (hs z hz) hV a)
  rw [localCharge, integral_finsetSum _ (fun a _ => (ht a).1)]
  simp only [(ht _).2.2, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun a _ => (ht a).2.1), neg_eq_zero]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  dsimp only [Pi.zero_apply]
  rw [← Finset.sum_mul]
  by_cases hz : z ∈ tsupport g
  · rw [hg.current_closed l (hs z hz) hV hk, zero_mul]
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
