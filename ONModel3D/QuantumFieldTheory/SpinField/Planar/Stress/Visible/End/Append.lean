module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Fourth

/-! The ordinary product of two magnetic windows is the iterated
integral of their joint kernel, with no separation assumptions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open FirstZero.Ball (integrate)

namespace Block

private theorem append_volume {n m : ℕ} :
    MeasurePreserving (fun p : Config 2 n × Config 2 m => Fin.append p.1 p.2) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + m) => Point 2)
    finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin m => Point 2))
  convert h using 1
  funext p i
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, ← finSumFinEquiv_apply_left, Equiv.piCongrLeft_apply_apply]
    rfl
  | right j =>
    rw [Fin.append_right, ← finSumFinEquiv_apply_right, Equiv.piCongrLeft_apply_apply]
    rfl

private theorem integral_append {n m : ℕ} {F : Config 2 (n+m) → ℝ} (hF : Integrable F) :
    ∫ p, F p = ∫ y : Config 2 m, ∫ x : Config 2 n, F (Fin.append x y) := by
  have h := append_volume (n := n) (m := m)
  have hi := h.integrable_comp_of_integrable hF
  have he := integral_map (f := F) h.measurable.aemeasurable (by
      rw [h.map_eq]
      exact hF.aestronglyMeasurable)
  rw [h.map_eq] at he
  exact he.trans (integral_prod_symm _ hi)

theorem moment_join (hm : RepresentsCompactMoments μ K) {a b : Block}
    (ha : a.compact) (hb : b.compact) :
    mixedMoment μ (a.join b).tests =
      ∫ y : Config 2 b.n, (∏ i, b.f i (y i)) *
        integrate (fun x : Config 2 a.n =>
          K (a.n+b.n) (Fin.append a.l b.l) (Fin.append x y)) a.f := by
  obtain ⟨hi, he⟩ := hm _ (a.join b).l (a.join b).f (compact_join ha hb)
  refine he.trans ((integral_append (n := a.n) (m := b.n) hi).trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [integrate]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [join]
  refine Eq.trans (congrArg (K (a.n+b.n) (Fin.append a.l b.l) (Fin.append x y) * ·)
    (Fin.prod_univ_add (a := a.n) (b := b.n)
      (fun i => Fin.append a.f b.f i (Fin.append x y i)))) ?_
  simp only [Fin.append_left, Fin.append_right]
  ring

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
