module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Coordinate
public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Result

/-! Summing regular symbols and transferring the coefficient to the regular representative. -/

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

variable {M : ℕ} {c : ℝ}

open PhaseDiagram
open FixedCenter.Large (prismMap)
variable {ν : ProbabilityMeasure (SpinConfiguration N)}

open Stiffness (HasSymbol HasSpinAmplitude IsPhase IsScaleRegular spinKernel zone momentumSq)
open Stiffness.Ward (Reads)

variable {K : Site → ℝ} {F : Stiffness.Momentum → ℂ}

theorem finite_symbol {ι : Type} (s : Finset ι) (K : ι → Site → ℝ)
    (F : ι → Stiffness.Momentum → ℂ)
    (h : ∀ i, HasSymbol (K i) 0 (F i) ∧ IsScaleRegular 1 (F i)) :
    HasSymbol (fun x => ∑ i ∈ s, K i x) 0 (fun k => ∑ i ∈ s, F i k) ∧
      IsScaleRegular 1 (fun k => ∑ i ∈ s, F i k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Stiffness.hasSymbol_zero,Stiffness.isScaleRegular_zero⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(h i).1.add ih.1,(h i).2.add ih.2⟩

theorem same_limit {G : Stiffness.Momentum → ℂ} (hF : HasSymbol K 0 F)
    (hG : HasSymbol K 0 G)
    (hp : Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 (A : ℂ))) :
    Tendsto (fun k => momentumSq k * G k) (𝓝[≠] 0) (𝓝 (A : ℂ)) := by
  refine hp.congr' ?_
  have he : ∀ᶠ k : Stiffness.Momentum in 𝓝[≠] 0, k ∈ interior zone :=
    nhdsWithin_le_nhds (isOpen_interior.mem_nhds (Stiffness.Vanish.mem_interior_zone (by simp)))
  filter_upwards [he,self_mem_nhdsWithin] with k hk hn
  rw [hF.eqOn hG ⟨hk,hn⟩]

theorem axis_symbol (hβ : 0 < β) (hν : IsPhase β ν) {e : Spin N}
    (hA : HasSpinAmplitude ν e A) (i : Fin N) :
    ∃ F, HasSymbol (spinKernel ν (axis i) (axis i)) 0 F ∧ IsScaleRegular 1 F ∧
      Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0)
        (𝓝 ((A * (1-e.val i ^2) : ℝ) : ℂ)) := by
  obtain ⟨F,hF,hp⟩ := hA (axis i) (axis i)
  obtain ⟨G,hG,hr⟩ := Stiffness.hasSpinSymbols hβ hν (axis i) (axis i)
  have he : ⟪axis i, axis i⟫_ℝ = 1 := by simp [axis]
  rw [he,real_inner_comm (axis i) e.val, axis_inner, ← pow_two] at hp
  exact ⟨G,hG,hr,same_limit hF hG hp⟩

theorem trace_coefficient (e : Spin N) (A : ℝ) :
    (∑ i : Fin N, A * (1-e.val i ^2)) = ((N.val : ℝ)-1) * A := by
  have he : ∑ i : Fin N, e.val i ^2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq e.val
    simpa only [Real.norm_eq_abs,sq_abs,norm_eq_of_mem_sphere,one_pow] using h.symm
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,he,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_comm]

theorem trace_symbol (hβ : 0 < β) (hν : IsPhase β ν) {e : Spin N}
    (hA : HasSpinAmplitude ν e A) :
    ∃ F, HasSymbol (connected ν) 0 F ∧ IsScaleRegular 1 F ∧
      Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0)
        (𝓝 ((((N.val : ℝ)-1)*A : ℝ) : ℂ)) := by
  choose F hF hr hp using axis_symbol hβ hν hA
  have hs := finite_symbol Finset.univ (fun i => spinKernel ν (axis i) (axis i)) F
    (fun i => ⟨hF i,hr i⟩)
  rw [trace_kernel hν.stationary] at hs
  refine ⟨_,hs.1,hs.2,?_⟩
  simp only [← trace_coefficient e A,Complex.ofReal_sum, Finset.mul_sum]
  exact tendsto_finsetSum _ fun i _ => hp i

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
