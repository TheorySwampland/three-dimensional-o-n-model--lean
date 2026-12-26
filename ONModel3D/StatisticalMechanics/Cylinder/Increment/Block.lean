module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Vector
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Translate

/-! Positive temporal tests on arbitrary finite blocks of a layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

variable {ι : Type} [Fintype ι]

def block (N : ℕ+) (p : ι → Square L) : C(Layer N L, SpinSpace N) :=
  ⟨fun s => ∑ i, (s (p i)).val, by fun_prop⟩

theorem block_eq (N : ℕ+) (β : ℝ) (p : ι → Square L) (m : ℕ) :
    traced β (block N p) m = ∑ i, ∑ j, corr N L β (p j-p i) m := by
  have hi (i j : ι) : Integrable (fun z => ⟪(z.1 (p i)).val,(z.2 (p j)).val⟫_ℝ)
      (couple N L β m) := integrable_of_continuous _ (continuous_two _ _ _)
  rw [traced_eq]
  simp only [block,ContinuousMap.coe_mk,sum_inner]
  simp only [inner_sum,corr_sub]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

def window (N : ℕ+) (β : ℝ) (p : ι → Square L) (a : ℕ →₀ ℝ) :=
  (∑ i, ∑ j, read N L β (p j - p i) a) / Fintype.card ι

theorem window_eq (N : ℕ+) (β : ℝ) (p : ι → Square L) (a : ℕ →₀ ℝ) :
    window N β p a = form (traced β (block N p)) a / Fintype.card ι := by
  unfold window
  rw [funext (block_eq N β p)]
  simp only [form_sum,read_eq]

theorem window_mono (N : ℕ+) (hβ : 0 ≤ β) (p : ι → Square L)
    (h : ∀ t, wave a t ≤ wave b t) :
    window N β p a ≤ window N β p b := by
  have hp : ∀ t, 0 ≤ wave (b-a) t := fun t => by
    rw [wave_eq,map_sub, ← wave_eq, ← wave_eq]
    exact sub_nonneg.mpr (h t)
  rw [window_eq,window_eq]
  have he := traced_nonneg hβ hp (block N p)
  rw [map_sub] at he
  exact div_le_div_of_nonneg_right (sub_nonneg.mp he) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
