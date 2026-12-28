module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Regular

/-! The first Ward derivative is integrated on physical space. Its
coefficient has the same support for every microscopic realization,
so the restricted packing argument applies after zero extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff
open QFTInfra.Foundation QFTInfra.CFT
open Stress.WardFlux (specialField special_smooth)
open MeasureTheory

variable {S : Finset (Point 2)} {x y : Point 2} {A D t ρ : ℝ}
variable {s : Slots} {G : Slots → ℝ → ℝ}

def Ward (ρ : ℝ) (G : Slots → ℝ → ℝ) : Prop :=
  ∀ s : Slots, Valid s → ∀ t ∈ Set.Icc (0:ℝ) 1,
    Regular G s t ∧ HasDerivAt (G s) (∫ y, integrand G s ρ t y) t

theorem extend_integrand (hs : Inside s) (G : Slots → ℝ → ℝ) (ρ t : ℝ) :
    Packing.addOne (extend G) s t (kernel (Packing.sites s) ρ t) = integrand G s ρ t := by
  funext y
  by_cases hy : y ∈ region (Point 2)
  · exact Finset.sum_congr rfl fun j _ => by
      rw [extend_eq ((inside_cons j).mpr ⟨hy,hs⟩),smul_eq_mul]
  simp [Packing.addOne,kernel_outside hy,integrand_outside hy]

theorem integral (G : Slots → ℝ → ℝ) (s : Slots) (ρ t : ℝ) :
    (∫ y, integrand G s ρ t y ∂area) = ∫ y, integrand G s ρ t y :=
  setIntegral_eq_integral_of_forall_compl_eq_zero
    fun _ hy => integrand_outside hy G s ρ t

theorem Ward.step {δ : ℝ} (h : Ward ρ G)
    (ha : Packing.Active area fraction δ s (kernel (Packing.sites s) ρ t))
    (hs : Packing.History fraction s) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ K : Point 2 → Entry → ℝ,
      Packing.Active area fraction δ s K ∧
        AEStronglyMeasurable (Packing.addOne (extend G) s t K) area ∧
        HasDerivAt (extend G s) (∫ y, Packing.addOne (extend G) s t K y ∂area) t := by
  refine ⟨_,ha,?_⟩
  by_cases hi : Inside s
  · obtain ⟨hc,hd⟩ := h s ⟨hs,hi⟩ t ht
    rw [extend_integrand hi,extend_eq hi,integral]
    exact ⟨(hc.continuous ρ).aestronglyMeasurable measurable_region,hd⟩
  have h₁ : extend G s = fun _ => 0 := by ext; exact ite_eq_right hi
  have h₂ (y : Point 2) (j : Entry) : extend G ((y,j)::s) t = 0 :=
    ite_eq_right (fun hh => hi ((inside_cons j).mp hh).2)
  have h₃ : Packing.addOne (extend G) s t (kernel (Packing.sites s) ρ t) = fun _ => 0 := by
    ext y
    simp [Packing.addOne,h₂]
  rw [h₃,h₁,integral_zero]
  exact ⟨aestronglyMeasurable_const,hasDerivAt_const _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
