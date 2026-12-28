module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Pair

/-! Split the compact moment formula into two independent blocks
of windows. The constant polynomial is included as an empty block.
The measure argument follows the concatenation in the Ising magnetic
smearing construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open Scaling.Collision

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

/-- Concatenated Lebesgue configurations. -/
theorem append_volume :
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

def mass (f : Fin n → RealTest) (x : Config 2 n) := ∏ i, f i (x i)

def density (K : Kernel 2) (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (u : Fin m → Fin 2) (g : Fin m → RealTest) (p : Config 2 n × Config 2 m) : ℝ :=
  K (n+m) (Fin.append l u) (Fin.append p.1 p.2) * (mass f p.1 * mass g p.2)

theorem moment (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (l : Fin n → Fin 2) {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i))
    (u : Fin m → Fin 2) {g : Fin m → RealTest} (hg : ∀ i, HasCompactSupport ⇑(g i)) :
    Integrable (density K l f u g) ∧
      (∫ p, density K l f u g p) = ⟪Law.color hm l f,Law.color hm u g⟫ := by
  have hh (i : Fin (n+m)) : HasCompactSupport ⇑(Fin.append f g i) := by
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hf _
    | right j => rw [Fin.append_right]; exact hg _
  let F := fun x : Config 2 (n+m) => K (n+m) (Fin.append l u) x * mass (Fin.append f g) x
  have he : density K l f u g =
      F ∘ (fun p : Config 2 n × Config 2 m => Fin.append p.1 p.2) := by
    funext p
    simp only [density, F, mass, Function.comp_apply, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right]
  obtain ⟨hi, hv⟩ := h _ (Fin.append l u) (Fin.append f g) hh
  change Integrable F at hi
  have ha := append_volume (n := n) (m := m)
  rw [he, Law.inner_color]
  refine ⟨ha.integrable_comp_of_integrable hi, Eq.trans ?_ hv.symm⟩
  have hp : AEStronglyMeasurable F (Measure.map (fun p : Config 2 n × Config 2 m =>
      Fin.append p.1 p.2) volume) := ha.map_eq.symm ▸ hi.aestronglyMeasurable
  exact (integral_map ha.measurable.aemeasurable hp).symm.trans
    (congrArg (fun ρ => ∫ x, F x ∂ρ) ha.map_eq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window
end
