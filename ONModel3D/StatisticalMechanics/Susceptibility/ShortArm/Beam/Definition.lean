module

public import ONModel3D.StatisticalMechanics.LeeYang.Bond
public import ONModel3D.StatisticalMechanics.LeeYang.Comparison

/-! Signals for a single observation and for a real wall with
an imaginary insertion at one site. The empty coordinate carries
the negative imaginary phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Beam

open LeeYang

variable {I : Type*} {N : ℕ+} {a j : Fin N}

def wall (a j : Fin N) (S : Finset I) (b : ℝ) (y : I) (t : ℝ) (σ : I → Spin N) : ℂ :=
  ((∑ i ∈ S, b * bias i j σ : ℝ) : ℂ) - Complex.I * ((t * bias y a σ : ℝ) : ℂ)

variable [DecidableEq I]

def site (x : I) (a j : Fin N) (t : ℝ) : Axis I N → ℝ :=
  beam (Pi.single x 1) a + t • beam (Pi.single x 1) j

theorem site_causal (x : I) (haj : a ≠ j) {t : ℝ} (ht : |t| ≤ 1) :
    site x a j t ∈ causal I a :=
  causal_beam (fun i => by rw [Pi.single_apply]; exact ite_nonneg zero_le_one le_rfl) haj ht

variable [Fintype I]

theorem signal_site (x : I) (haj : a ≠ j) (t : ℝ) (σ : I → Spin N) :
    signal a (site x a j t) σ = -Complex.I * (bias x a σ : ℂ) + (t : ℂ) * (bias x j σ : ℂ) := by
  rw [site,signal_signed haj,projection_single,projection_single,Complex.ofReal_mul,
    sub_eq_add_neg,neg_mul,add_comm]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Beam
end
