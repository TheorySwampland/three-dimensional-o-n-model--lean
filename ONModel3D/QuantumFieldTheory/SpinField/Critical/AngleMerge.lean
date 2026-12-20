module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.DiagonalOrder

/-! One diagonal comparison moves two small positive components to
their sum minus a small remainder, at cost at most a factor of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Real Set
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable (e : Equiv.Perm (Fin 3)) {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ρ : ProbabilityMeasure FrequencyTorus} {F : FrequencyTorus → ℝ} {a b c d : ℝ}

theorem toPhase_add (x y : ℝ) : toPhase (x+y) = toPhase x + toPhase y := by
  rw [toPhase,mul_add,AddCircle.coe_add]
  rfl

theorem toPhase_sub (x y : ℝ) : toPhase (x-y) = toPhase x - toPhase y := by
  rw [toPhase,mul_sub,AddCircle.coe_sub]
  rfl

theorem angleNorm_small (ha : a ∈ Ioc (0:ℝ) 1) : angleNorm (toPhase a) = a := by
  rw [angleNorm_toPhase,abs_of_pos ha.1]
  rw [abs_of_pos ha.1]
  linarith [ha.2,two_le_pi]

theorem toPhase_ne_zero (ha : a ∈ Ioc (0:ℝ) 1) : toPhase a ≠ 0 := by
  intro h
  have hp := ha.1
  rw [← angleNorm_small ha,h] at hp
  simp [angleNorm] at hp

def phaseTriple (a b c : ℝ) := frequencyTriple e (toPhase a) (toPhase b) (toPhase c)

theorem phaseTriple_offAxes (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (hc : c ∈ Ioc (0:ℝ) 1) : phaseTriple e a b c ∈ offAxes :=
  frequencyTriple_offAxes e (toPhase_ne_zero ha) (toPhase_ne_zero hb) (toPhase_ne_zero hc)

theorem phaseTriple_normal (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) (c : ℝ) :
    normalAngle e (phaseTriple e a b c) = |a-b| := by
  simp only [phaseTriple,normalAngle,frequencyTriple_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,← toPhase_sub]
  exact angleNorm_toPhase (abs_le.mpr (by constructor <;>
    linarith [ha.1,ha.2,hb.1,hb.2,two_le_pi]))

theorem phaseTriple_alias_angle (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (c : ℝ) (i : Fin 3) : angleNorm (phaseTriple e a b c i) ≤
      angleNorm (aliasFrequency e (phaseTriple e a b c) i) := by
  obtain ⟨i,rfl⟩ := e.surjective i
  fin_cases i <;> simp [aliasFrequency,diagonalOffset,phaseTriple]
  · exact angleNorm_add_halfTurn ((angleNorm_small ha).trans_le (ha.2.trans one_le_pi_div_two))
  · exact angleNorm_add_halfTurn ((angleNorm_small hb).trans_le (hb.2.trans one_le_pi_div_two))

theorem phaseTriple_alias_offAxes (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (hc : c ∈ Ioc (0:ℝ) 1) : aliasFrequency e (phaseTriple e a b c) ∈ offAxes := by
  intro i h
  have he := (angleNorm_pos (phaseTriple_offAxes e ha hb hc i)).trans_le
    (phaseTriple_alias_angle e ha hb c i)
  rw [h] at he
  simp [angleNorm] at he

theorem RegularSpectrum.merge (h : RegularSpectrum ρ F) (hρ : RepresentsSpinCorrelation ν ρ)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hc : c ∈ Ioc (0:ℝ) 1) (hab : a + b ≤ 1) (hd : 0 < d) (hda : d < a) (hdb : d < b) :
    F (phaseTriple e (a+b-d) d c) ≤ 2 * F (phaseTriple e a b c) := by
  have ha : a ∈ Ioc (0:ℝ) 1 := ⟨hd.trans hda,by linarith⟩
  have hb : b ∈ Ioc (0:ℝ) 1 := ⟨hd.trans hdb,by linarith⟩
  have hu : a+b-d ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hd' : d ∈ Ioc (0:ℝ) 1 := ⟨hd,hda.le.trans ha.2⟩
  have he := h.diagonal_order e hρ hr hs (phaseTriple_offAxes e ha hb hc)
    (phaseTriple_alias_offAxes e ha hb hc) (phaseTriple_offAxes e hu hd' hc)
    (phaseTriple_alias_offAxes e hu hd' hc)
  have hx : normalAngle e (phaseTriple e a b c) < normalAngle e (phaseTriple e (a+b-d) d c) := by
    rw [phaseTriple_normal e ha hb,phaseTriple_normal e hu hd',abs_of_pos (by linarith :
      0 < a+b-d-d)]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hsum := he (by simp [phaseTriple,← toPhase_add]) (by simp [phaseTriple]) hx
  have hle := h.antitone (phaseTriple_alias_offAxes e ha hb hc) (phaseTriple_offAxes e ha hb hc)
    (phaseTriple_alias_angle e ha hb c)
  unfold liftedSum at hsum
  linarith only [hsum,hle,h.nonneg (aliasFrequency e (phaseTriple e (a+b-d) d c))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
