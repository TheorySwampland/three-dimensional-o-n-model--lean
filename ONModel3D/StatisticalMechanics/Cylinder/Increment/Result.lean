module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Symbol
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Uniform

/-! Sharp upper bound on the pre-diffusive layer displacement. -/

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

theorem test_bound (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (h : Stiffness.ResponseLaw N β ρ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β ν ∧
    ∃ m : ℕ, 0 < m ∧ Even m ∧ ∀ M : ℕ, 0 < M →
      packet (spinTwoPoint ν) M (test m) ≤
        ((N.val : ℝ)-1) * spontaneousMagnetization N β ^2 / ρ + ε := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  obtain ⟨ν,hν,hx⟩ := h.realized x
  obtain ⟨e,_,_,hA⟩ := h.phase ν hν
  have hphase : IsPhase β ν := ⟨hν.2.1,hν.1,by
    rw [hx,norm_smul,Real.norm_of_nonneg hm.le,norm_eq_of_mem_sphere,mul_one]⟩
  obtain ⟨F,hF,hr,hp⟩ := trace_symbol hβ hphase (hA hm)
  obtain ⟨ha,he⟩ := h.product hm
  have hD : 0 ≤ ((N.val : ℝ)-1)*A :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ N.val by omega))) ha.le
  obtain ⟨m,hm',hev,hu⟩ := choose_test hD (connected_even hν.2.1) hF hr hp hε
  have hρ := h.onset.mpr hm
  refine ⟨ν,hν,m,hm',hev,fun M hM => ?_⟩
  rw [← connected_test ν m M, ← he, mul_div_assoc,mul_div_cancel_left₀ _ hρ.ne']
  exact hu M hM

theorem bound (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (h : Stiffness.ResponseLaw N β ρ A) (hb : Bands N β) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in widths,
      (L.val : ℝ)^2 / step L * gap N L β (step L) ≤
        ((N.val : ℝ)-1) * spontaneousMagnetization N β ^ 2 / ρ + ε := by
  intro ε hε
  let η := ε/3
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨ν,hν,m,hp,he,hu⟩ := test_bound hN hβ hm h hη
  obtain ⟨M,hM,ht⟩ := truncate hβ hb hp he hη
  have hw := packet_limit hN hβ hν M (test m)
  filter_upwards [step_large m,ht, hw.eventually_le_const
    (lt_add_of_pos_right _ hη)] with L hj ht hw
  refine (displacement_le N L hβ.le hp hj).trans (ht.trans ?_)
  linarith only [hw,hu M hM,show 3*η = ε by unfold η; ring]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
