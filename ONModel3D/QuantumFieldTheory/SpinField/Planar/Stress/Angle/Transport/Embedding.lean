module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Definition
public import Mathlib.Data.Sym.Sym2
import ONModel3D.StatisticalMechanics.PhaseDiagram.Split

/-!
# Transport of the transverse response

A vertex injection and an edge injection preserve the response when the
fields and couplings are extended by zero. Each edge may change orientation
independently. The unused spins integrate out against their probability law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Transport

open MeasureTheory StatisticalMechanics
open StatisticalMechanics.LeeYang (prior mean partition projection)
open StatisticalMechanics.LayerBridge.Capacity (exchange)
open StatisticalMechanics.Stiffness.Slab (act kernel)

variable {V W E F : Type} {N : ℕ+}

def zeroExtend (j : V ↪ W) (a : V → ℝ) : W → ℝ := Function.extend j a 0

@[simp] theorem zeroExtend_apply (j : V ↪ W) (a : V → ℝ) (x : V) :
    zeroExtend j a (j x) = a x :=
  j.injective.extend_apply a 0 x

theorem zeroExtend_outside (j : V ↪ W) (a : V → ℝ) {x : W} (hx : x ∉ Set.range j) :
    zeroExtend j a x = 0 :=
  Function.extend_apply' a (0 : W → ℝ) x hx

theorem zeroExtend_nonneg (j : V ↪ W) {a : V → ℝ} (ha : 0 ≤ a) :
    0 ≤ zeroExtend j a := by
  intro x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y,rfl⟩ := hx
    rw [zeroExtend_apply]
    exact ha y
  · exact (zeroExtend_outside j a hx).symm.le

theorem zeroExtend_le (j : V ↪ W) {a : V → ℝ} {a' : W → ℝ} (ha' : 0 ≤ a')
    (hle : ∀ x, a x ≤ a' (j x)) : zeroExtend j a ≤ a' := by
  intro x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y,rfl⟩ := hx
    exact (zeroExtend_apply j a y).le.trans (hle y)
  · exact (zeroExtend_outside j a hx).le.trans (ha' x)

theorem zeroExtend_add (j : V ↪ W) (a b : V → ℝ) :
    zeroExtend j (a + b) = zeroExtend j a + zeroExtend j b := by
  funext x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y,rfl⟩ := hx
    simp
  · simp [zeroExtend_outside j _ hx]

theorem zeroExtend_equiv (e : V ≃ W) (a : W → ℝ) :
    zeroExtend e.toEmbedding (a ∘ e) = a := by
  funext x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact zeroExtend_apply e.toEmbedding _ y

variable [Fintype V] [Fintype W]

open StatisticalMechanics.PhaseDiagram in
theorem integral_restrict (j : V ↪ W) (G : (V → Spin N) → ℝ) :
    (∫ σ, G (σ ∘ j) ∂prior W N) = ∫ η, G η ∂prior V N := by
  classical
  let U := {x : W // x ∉ Set.range j}
  let e : V ⊕ U ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl U)).trans
      (Equiv.sumCompl (· ∈ Set.range j))
  have hj (η : V → Spin N) (ζ : U → Spin N) : joinSpins N e (η,ζ) ∘ j = η :=
    funext fun x => joinSpins_left e η ζ x
  refine ((joinSpins_preserving N e).integral_comp' (fun σ => G (σ ∘ j))).symm.trans ?_
  have : SFinite (spinProduct N V) := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have : SFinite (spinProduct N U) := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  simp only [hj]
  rw [integral_fun_fst G, probReal_univ, one_smul]

theorem mean_restrict (j : V ↪ W) (H G : (V → Spin N) → ℝ) :
    mean (fun σ => H (σ ∘ j)) (fun σ => G (σ ∘ j)) = mean H G := by
  unfold mean partition
  rw [integral_restrict j (fun η => G η * Real.exp (H η)),
    integral_restrict j (fun η => Real.exp (H η))]

variable [Fintype E] [Fintype F] {u v : E → V} {p q : F → W}

theorem act_embedding (j : V ↪ W) (k : E ↪ F)
    (hedge : ∀ e, s(p (k e), q (k e)) = s(j (u e), j (v e)))
    (i : Fin N) (J : E → ℝ) (h : V → ℝ) (σ : W → Spin N) :
    act i u v J h (σ ∘ j) = act i p q (zeroExtend k J) (zeroExtend j h) σ := by
  unfold act exchange projection
  congr 1
  · refine Fintype.sum_of_injective k k.injective _ _ ?_ ?_
    · intro e he
      rw [zeroExtend_outside k J he, zero_mul]
    · intro e
      rw [zeroExtend_apply]
      rcases Sym2.eq_iff.mp (hedge e) with ⟨hp,hq⟩ | ⟨hp,hq⟩
      · rw [hp,hq]
        rfl
      · rw [hp,hq,real_inner_comm]
        rfl
  · refine Fintype.sum_of_injective j j.injective _ _ ?_ ?_
    · intro x hx
      rw [zeroExtend_outside j h hx, zero_mul]
    · intro x
      rw [zeroExtend_apply]
      rfl

theorem kernel_embedding (j : V ↪ W) (k : E ↪ F)
    (hedge : ∀ e, s(p (k e), q (k e)) = s(j (u e), j (v e)))
    (i l : Fin N) (J : E → ℝ) (h : V → ℝ) (x y : V) :
    kernel i l u v J h x y =
      kernel i l p q (zeroExtend k J) (zeroExtend j h) (j x) (j y) := by
  unfold kernel
  rw [← mean_restrict j, funext (act_embedding j k hedge i J h)]
  rfl

theorem cross_embedding (j : V ↪ W) (k : E ↪ F)
    (hedge : ∀ e, s(p (k e), q (k e)) = s(j (u e), j (v e)))
    (J : E → ℝ) (a b : V → ℝ) :
    cross u v J a b = cross p q (zeroExtend k J) (zeroExtend j a) (zeroExtend j b) := by
  unfold cross Susceptibility.Ray.T
  refine Fintype.sum_of_injective j j.injective _ _ ?_ ?_
  · intro x hx
    simp [zeroExtend_outside j a hx]
  intro x
  refine Fintype.sum_of_injective j j.injective _ _ ?_ ?_
  · intro y hy
    simp [zeroExtend_outside j b hy]
  intro y
  rw [zeroExtend_apply, zeroExtend_apply, kernel_embedding j k hedge, zeroExtend_add]

theorem cross_equiv (j : V ≃ W) (k : E ≃ F)
    (hedge : ∀ e, s(p (k e), q (k e)) = s(j (u e), j (v e)))
    (J : F → ℝ) (a b : W → ℝ) :
    cross u v (J ∘ k) (a ∘ j) (b ∘ j) = cross p q J a b := by
  rw [cross_embedding j.toEmbedding k.toEmbedding hedge, zeroExtend_equiv, zeroExtend_equiv,
    zeroExtend_equiv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Transport
end
