module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Label

/-! The uniform harmonic row estimate on the actual free lattice. Use the same translated auxiliary site for all centers, with orientations selected only during the exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic

open MeasureTheory Threshold Dipole
open StatisticalMechanics.PhaseDiagram
open XY (evaluation)
open Qualification (amplitude amplitude_pos)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {x y : ι → Site} {r L : ℕ} {U B C K : ℝ}

open Dipole.Label (Far)
open NearLeg.Mirror (tip tip_axial)
open Separate (contact)

def Sparse (x : ι → Site) (r : ℕ) (ε : ℝ) :=
  Function.Injective x ∧ ∀ i, (∑ j, (r:ℝ)/dist (x i) (x j)) ≤ ε

variable {ε : ℝ}

theorem Sparse.separated (h : Sparse x r ε) (he : ε ≤ 1/((L:ℝ)+2))
    (i j : ι) (hij : i ≠ j) : Far ((L+2)*r) (x i) (x j) := by
  have hp : 0 < dist (x i) (x j) := dist_pos.mpr (h.1.ne hij)
  have ht := (Finset.single_le_sum (f := fun k => (r:ℝ)/dist (x i) (x k))
    (fun _ _ => by positivity) (Finset.mem_univ j)).trans ((h.2 i).trans he)
  rw [div_le_div_iff₀ hp (by positivity),one_mul,mul_comm] at ht
  simpa only [Far,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using ht

theorem Sparse.small (h : Sparse x r ε) (hK : 0 < K) (he : ε ≤ 1/(64*K)) :
    Row.Small (contact K r x) := by
  refine ⟨fun i j => by unfold contact; positivity,fun i => ?_⟩
  have ht := (le_div_iff₀ (by positivity)).mp ((h.2 i).trans he)
  simp only [contact,mul_div_assoc,← Finset.mul_sum]
  linarith only [ht]

def RowBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε C : ℝ) :=
  ∀ {ι : Type} [Fintype ι] {x : ι → Site} {r : ℕ},
    0 < r → Sparse x r ε → ∀ q : ι → Label, value ν q x ≤
      scale q (2*Real.sqrt (axial ν r)) (4*(C*amplitude ν (r/4)))

theorem row_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ RowBound ν ε C := by
  obtain ⟨L,K,A,hL,hK,hA,h⟩ := Mirror.constants hν
  refine ⟨min (1/((L:ℝ)+2)) (1/(64*K)),A,by positivity,hA,?_⟩
  intro J _ X r hr hs q
  classical
  let Y := fun i => tip r 0 (X i)
  refine of_uniform (V := contact K r X) (y := Y) ?_ q
  intro b a hb
  have he (i) : twoPoint ν (X i - Y i) = axial ν r := by
    rw [← neg_sub,twoPoint_neg hν]
    exact tip_axial hν _ _ _
  exact (Separate.pair hν hr hL hK (mul_pos hA (amplitude_pos hν _)) (h r hr)
    (fun _ => Mirror.edge_tip ..) he (hs.separated (min_le_left ..))
    (hs.small hK (min_le_right ..)) hb).input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic
end
