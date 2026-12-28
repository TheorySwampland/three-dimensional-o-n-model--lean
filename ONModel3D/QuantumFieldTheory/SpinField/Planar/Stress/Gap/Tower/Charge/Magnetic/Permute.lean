module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Power

/-! Permutation symmetry for a joint limit, and its restriction to the
magnetic and symmetric tensor labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace Fixed.Gap

open NonGaussian Scaling QFTInfra.CFT
open Critical.Interaction hiding radius
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open WardFlux.Single (Killing localAction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
  {m k : ℕ} {x p : Point 2} {y : Config 2 m} {l : Fin m → ι}
  {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r ρ Δ : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

theorem PointSource.Joint.permute (hj : PointSource.Joint ν Y H)
    (hn : Tendsto n atTop atTop) (l : Fin m → ι) {y : Config 2 m}
    (hy : Function.Injective y) (e : Fin k ≃ Fin m) :
    H k (l ∘ e) (y ∘ e) = H m l y := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have ht {r : ℕ} (q : Fin r → ι) {w : Config 2 r} (hw : Function.Injective w) :=
    hj.tendsto q (x := fun j => Stencil.site (mesh (n j)) ∘ w) hw (Stencil.tendsto_config ha (tendsto_const_nhds (x := w)))
  refine tendsto_nhds_unique_of_eventuallyEq (ht (l ∘ e) (hy.comp e.injective)) (ht l hy)
    (Eventually.of_forall fun j => ?_)
  unfold PointSource.reading Transfer.productWord
  exact integral_congr_ae (ae_of_all _ fun s =>
    e.prod_comp (fun i => (Y (l i)).X j
      (QFTInfra.LatticeMaximalCorrelation.translate (Stencil.site (mesh (n j)) (y i)) s)))

namespace Tower.Charge.Magnetic

def Known (H : PointSource.Collection ι) (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι)
    (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2 ⊕ Fin 3 × Fin 3) {y : Config 2 m},
    Function.Injective y →
      H m (Sum.elim σ τ ∘ l) y = G m (Sum.map id Insertion.pair ∘ l) y

end Tower.Charge.Magnetic

end Fixed.Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
