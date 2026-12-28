module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Energy

/-! The error of a two-sided report is charged only to the projection loss on its inner side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Matrix Posterior.Precision

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {P I J K L A B : Type} [Fintype P] [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Fintype A] [Fintype B]

namespace White

variable (μ : Grid.Law) (S : Finset Site) {G : P → Observable}
  (hG : ∀ p, Measurable (G p)) {X : K → Observable} {Y : L → Observable}
  (hx : ∀ k, Continuous (X k)) (hy : ∀ l, Continuous (Y l))
  (M : Matrix K (I × Fin 2 ⊕ (A ⊕ B)) ℝ) (N : Matrix L (I × Fin 2 ⊕ (A ⊕ B)) ℝ)
  (U : Matrix K (I × Fin 2) ℝ)
  [DecidableEq K] [DecidableEq L]

include hG hx hy in
theorem exact_loss (e : P ≃ (K ⊕ L)) (hz : ∀ σ,
    Precision.signal G σ = Sum.elim (Precision.signal X σ) (Precision.signal Y σ) ∘ e)
    (hM : M*Mᵀ = 1) (hN : N*Nᵀ = 1) (hMN : M*Nᵀ = 0)
    (hu : ∀ k i, M k (.inl i) = U k i)
    (hMB : ∀ k b, M k (.inr (.inr b)) = 0) (hNA : ∀ l a, N l (.inr (.inl a)) = 0) :
    ∑ a, gain μ (read S) (joined M N X Y) (joined M N X Y (.inr (.inl a))) =
      difference μ S G X U := by
  classical
  have he : joined M N X Y = project (Merge.stack e M N) G := by
    funext i σ
    exact congrFun ((congrArg ((Merge.stack e M N)ᵀ *ᵥ ·) (hz σ)).trans
      (Merge.stack_signal e M N _ _)).symm i

  have hh (x : Observable) (h : Continuous x) :
      gain μ (read S) (joined M N X Y) x = gain μ (read S) G x := by
    rw [he]
    exact gain_project μ S hG (Merge.stack_gram e hM hN hMN) h.measurable
  exact (Finset.sum_congr rfl (fun a _ => hh _ (continuous_joined M N hx hy
    (.inr (.inl a))))).trans (loss_gain μ S hG M N U hM hu hMB hNA hx hy)

omit [Fintype I] [Fintype A] [Fintype B] in
theorem full_signal (H : I × Fin 2 ⊕ (A ⊕ B) → Observable) :
    Sum.elim (fun i => H (.inl i)) (two (fun a => H (.inr (.inl a)))
      (fun b => H (.inr (.inr b))) 1 1) = H := by
  funext i σ
  rcases i with i | (a | b) <;> simp [two,Precision.scale]

include hG hx hy in
theorem cost (e : P ≃ (K ⊕ L)) (hz : ∀ σ,
    Precision.signal G σ = Sum.elim (Precision.signal X σ) (Precision.signal Y σ) ∘ e)
    (hM : M*Mᵀ = 1) (hN : N*Nᵀ = 1) (hMN : M*Nᵀ = 0)
    (hu : ∀ k i, M k (.inl i) = U k i)
    (hMB : ∀ k b, M k (.inr (.inr b)) = 0) (hNA : ∀ l a, N l (.inr (.inl a)) = 0) :
    let H := joined M N X Y

    excess ((μ.toMeasure.prod (Heat.noise (I × Fin 2 ⊕ (A ⊕ B)))).map
        (triple (read S) (fun i => H (.inl i))
          (fun a => H (.inr (.inl a))) (fun b => H (.inr (.inr b))))) measurable_fst ≤
      ENNReal.ofReal (difference μ S G X U / 2) := by
  have hh := continuous_joined M N hx hy
  have ht := predicted μ (continuous_read S).measurable
    (fun i => hh (.inl i)) (fun a => hh (.inr (.inl a))) (fun b => hh (.inr (.inr b)))
  rw [full_signal,exact_loss μ S hG hx hy M N U e hz hM hN hMN hu hMB hNA] at ht
  exact ht

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
