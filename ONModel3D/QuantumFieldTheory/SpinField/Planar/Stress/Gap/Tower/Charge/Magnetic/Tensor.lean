module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split

/-!
# Ward action on a passive stress label

The active polarization and the variation of the passive label both
use the same nine real components. The symmetric part is recovered
before applying the local two-tensor Ward identity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι} {m : ℕ} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {r : ℝ} {k : ℕ}

namespace Magnetic

variable {G : ScalarStressKernel 2 (Fin 2)} {σ : Fin 2 → ι}

/-- Expanding all nine pairs recovers the symmetric part of an arbitrary matrix. -/
theorem pair_sum (A : Tensor) :
    ∑ s : Fin 3 × Fin 3, (A s.1 s.2 / 2) • Insertion.pair s = Splitting.symmetricPart A := by
  ext i j
  simp only [Insertion.pair,smul_add,Matrix.smul_single,smul_eq_mul,mul_one,
    Finset.sum_add_distrib,Matrix.add_apply,Matrix.sum_apply,Matrix.single_apply,
    Fintype.sum_prod_type,Splitting.symmetricPart,Matrix.smul_apply,Matrix.transpose_apply]
  simp [ite_and]
  ring

/-- A nonsymmetric test gives the same value as its symmetric part. -/
theorem Known.contract (hk : Known H σ τ G) (hs : G.IsConservedTraceless)
    (q : Fin m → Fin 2 ⊕ Fin 3 × Fin 3) {x : Point 2}
    (hi : Function.Injective (Fin.cons x y)) (A : Tensor) :
    T H τ (Sum.elim σ τ ∘ q) y A x =
      G (m+1) (Fin.cons (.inr A) (Sum.map id Insertion.pair ∘ q)) (Fin.cons x y) := by
  let g := Sum.map (id : Fin 2 → Fin 2) Insertion.pair ∘ q
  have hp := isPolarized_of_conserved hs (m+1) (Fin.cons (.inr A) g) (Fin.cons x y) hi 0
  simp only [Fin.cons_zero,Fin.update_cons_zero] at hp
  let F := fun D : Tensor => G (m+1) (Fin.cons (.inr D) g) (Fin.cons x y)
  have hf : IsLinearMap ℝ F := hp.1
  let L := hf.mk' _
  rw [← Splitting.head_symmetric hs hi _ A]
  change T H τ _ y A x = L (Splitting.symmetricPart A)
  rw [← pair_sum,map_sum,Fintype.sum_prod_type,T]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul,smul_eq_mul]
  have he := hk (Fin.cons (.inr (a,b)) q) hi
  simp only [Fin.comp_cons] at he
  exact congrArg (fun w => A a b / 2 * w) he

theorem Known.word (hk : Known H σ τ G)
    (s : Fin 3 × Fin 3) (q : Fin m → Fin 2)
    {w : Config 2 (m+1)} (hi : Function.Injective w) :
    H (m+1) (Fin.cons (τ s) (σ ∘ q)) w =
      WardFlux.StressAction.word G (Insertion.pair s) q w := by
  have he := hk (Fin.cons (.inr s) (.inl ∘ q)) hi
  simp only [Fin.comp_cons] at he
  exact he

theorem Known.pureTensor (hk : Known H σ τ G) (hs : G.IsConservedTraceless)
    (hl : WardFlux.StressAction.TensorLaw G) (s : Fin 3 × Fin 3) :
    PureSlot H τ σ (τ s) spinMass (frame s) := by
  intro m l p y V g hi hv hK hg hgc hgp hgy
  have hl' := hl (Insertion.pair s) l (Insertion.pair_symm s) hi hv hK hg hgc
    (by simpa only [Fin.cons_zero] using hgp)
    (fun j => by simpa only [Fin.cons_succ] using hgy j)
  refine Eq.trans ?_ (hl'.trans ?_)
  · refine integral_congr_ae ?_
    have hn : ∀ᵐ x : Point 2, ∀ i, x ≠ (Fin.cons p y : Config 2 (m+1)) i :=
      ae_all_iff.mpr fun i => volume.ae_ne _
    filter_upwards [hn] with x hx
    have hd : Function.Injective (Fin.cons x (Fin.cons p y)) :=
      Fin.cons_injective_iff.mpr ⟨fun ⟨i,he⟩ => hx i he.symm,hi⟩
    have he := hk.contract hs (Fin.cons (.inr s) (.inl ∘ l)) hd (weight V g x)
    simp only [Fin.comp_cons] at he
    exact he
  · let w : Config 2 (m+1) := Fin.cons p y
    have he : H (m+1) (Fin.cons (τ s) (σ ∘ l)) =ᶠ[𝓝 w]
        WardFlux.StressAction.word G (Insertion.pair s) l := by
      filter_upwards [(isOpen_injective_config (m+1)).eventually_mem (x := w) hi] with z hz
      exact hk.word s l hz
    dsimp only [w] at he
    rw [WardFlux.StressAction.atHead,response,Fin.cons_zero,he.fderiv_eq,he.eq_of_nhds]
    exact congrArg (fun w => _ + w) (hk.contract hs (.inl ∘ l) hi (frame s V p)).symm

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
