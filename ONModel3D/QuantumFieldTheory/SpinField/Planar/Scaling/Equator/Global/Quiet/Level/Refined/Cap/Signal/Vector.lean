module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Plan

/-! Weighted sums of paired vectors and readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores joined combined joined_fine)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (Measurement)
open scoped Topology InnerProductSpace

variable {β ι κ : Type} [Fintype β] [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {E T V : Set ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x z : β → H} {c : β → ℝ}
    {y Ω : H} {s a b r u C : ℝ} {B : VonNeumannAlgebra H} {U : Motion H}
    {f : β → Finset (Finset ι) → ℝ} {g : β → Finset (Finset κ) → ℝ}

open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Section (charge)
open Refined.Dyadic (step)
variable {K : Submodule ℂ H} {q l A R t : ℝ} {N S : Set ℂ} {p : ℂ} {n : ℕ}
    {w : H}

def total (c : β → ℝ) (z : β → H) := ∑ i, (c i : ℂ) • z i

omit [CompleteSpace H] in
theorem mem (c : β → ℝ) (hz : ∀ i, z i ∈ K) : total c z ∈ K :=
  K.sum_mem fun i _ => K.smul_mem _ (hz i)

omit [CompleteSpace H] in
theorem maps (c : β → ℝ) (z : β → H) (L : H →L[ℂ] H) :
    total c (fun i => L (z i)) = L (total c z) := by
  simp only [total,map_sum,map_smul]

omit [CompleteSpace H] in
theorem pair {F : β → ℝ} (c : β → ℝ) (h : ∀ i, F i = (⟪w,z i⟫_ℂ).re) :
    ∑ i, c i * F i = (⟪w,total c z⟫_ℂ).re := by
  simp only [total,inner_sum,inner_smul_right,Complex.re_sum,Complex.re_ofReal_mul,h]

theorem centered {F : H → ℝ} {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    (c : β → ℝ) (hp : ∀ i, Quarter.Pairs u v (x i) (z i) 1) (hx : ∀ i, ‖x i‖ = 1)
    (hΩ : ‖Ω‖ = 1) (hu : U Ω = Ω) (hb : conjugate U B = B)
    (he : ∀ y a, ‖y‖ = 1 → Quarter.Pairs u v y a 1 → F y = (⟪w,a⟫_ℂ).re)
    (hf : ∀ i, F (U (x i)) = F (x i)) :
    ∑ i, c i * (F (x i) - F Ω) = (⟪w,Scalar.center Ω U (total c z)⟫_ℂ).re := by
  rw [← maps]
  exact pair c fun i => Match.centered (hp i) (hx i) hΩ hu hb he (hf i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
