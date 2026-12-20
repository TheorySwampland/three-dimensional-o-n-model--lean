module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Fluctuation
public import ONModel3D.StatisticalMechanics.Translation
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import NonzeroQFT.EuclideanTranslationTest
import NonzeroQFT.EuclideanCutoff

/-! Physical translations of vector Schwartz tests. Moving the test by
`x ↦ x + a/R` corresponds to the opposite translation of the lattice
configuration. Rounding in lattice units approximates any displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter QFTInfra.Foundation
open scoped Topology
open QFTModel.ONModel3D.StatisticalMechanics (shift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (continuous_schwartz_shift translationSite tendsto_latticePoint_translationSite)

variable {N : ℕ+}

def spatialShift (u : Point 2) (f : SpinTest N) : SpinTest N :=
  f.compSubConstCLM ℝ (-u)

theorem spatialShift_apply (u : Point 2) (f : SpinTest N) (x : Point 2) :
    spatialShift u f x = f (x + u) := by
  rw [spatialShift,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add]

theorem continuous_spatialShift (f : SpinTest N) : Continuous (fun u => spatialShift u f) := by
  have hc (i : Fin N) : Continuous fun u => Critical.componentTest i
      (Critical.projectTest i (spatialShift u f)) := by
    let L : SchwartzMap (Point 2) ℂ →L[ℝ] SpinTest N := SchwartzMap.postcompCLM
      (Complex.reCLM.smulRight (EuclideanSpace.single i (1 : ℝ)))
    let g := (Critical.projectTest i f).postcompCLM Complex.ofRealCLM
    exact L.continuous.comp ((continuous_schwartz_shift g).comp continuous_neg)
  exact (continuous_finsetSum Finset.univ fun i _ => hc i).congr
    fun u => Critical.sum_component_project (spatialShift u f)

theorem samplePoint_add (R : Scale) (x y : Site) :
    samplePoint R (x + y) = samplePoint R x + samplePoint R y := by
  funext i
  simp only [samplePoint,Pi.add_apply,Int.cast_add,add_div]

theorem fluctuation_shift (v : SpinSpace N) (R : Scale) (σ : SpinConfiguration N)
    (a : Site) (f : SpinTest N) :
    fluctuation v R σ (spatialShift (samplePoint R a) f) =
      fluctuation v R (shift (-a) σ) f := by
  have h (τ : SpinConfiguration N) (g : SpinTest N) :
      HasSum (fun x => atom v R τ x g) (fluctuation v R τ g) :=
    (hasSum_atom v R τ).mapL (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) g)
  rw [← (h σ _).tsum_eq,← (h (shift (-a) σ) f).tsum_eq,
    ← (Equiv.addLeft a).tsum_eq (fun x => atom v R (shift (-a) σ) x f)]
  apply tsum_congr
  intro x
  change _ = atom v R (shift (-a) σ) (a + x) f
  rw [atom_apply,atom_apply,spatialShift_apply,samplePoint_add,add_comm (samplePoint R a)]
  simp only [shift,neg_add_cancel_left]

theorem exists_tendsto_samplePoint {R : ℕ → Scale} (hR : Tendsto R atTop atTop)
    (u : Point 2) :
    ∃ a : ℕ → Site, Tendsto (fun j => samplePoint (R j) (a j)) atTop (𝓝 u) := by
  refine ⟨fun j => translationSite (R j).val⁻¹ u,?_⟩
  simp only [samplePoint_eq_latticePoint]
  exact tendsto_latticePoint_translationSite (a := fun j => (R j).val⁻¹)
    ⟨fun j => inv_pos.mpr (R j).property,(tendsto_Ioi_atTop.mp hR).inv_tendsto_atTop⟩ u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
