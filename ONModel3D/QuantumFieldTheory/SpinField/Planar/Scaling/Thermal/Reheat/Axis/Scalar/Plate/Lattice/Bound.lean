module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Schwarz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Riesz
import Mathlib.Tactic.Positivity

/-! A real lattice observation on the negative side gives a
bounded functional on the whole positive probe space. The
reflected second moment suffices, even for singular readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

local notation "Ω" => SpinConfiguration 2

private theorem positive_norm (b : Length.Band) {Z : Ω → ℂ} (hc : Continuous Z)
    (hp : Positive Z) :
    0 ≤ (∫ σ, conj (Z (σ ∘ axisReflection 0 0)) * Z σ ∂(XY.freeState b).toMeasure).re := by
  obtain ⟨A,hA,hs⟩ := hp
  have h := schwarz_complex b (W := fun _ => 1) (T := ∅) (by simp) hA
    continuous_const hc (fun _ _ _ => rfl) hs
  simpa only [one_pow,integral_const,probReal_univ,one_smul,one_mul] using (sq_nonneg _).trans h

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {X : ℕ → Ω → ℝ} {f : Probe → ℂ} {D : ℝ}

theorem measured.bounded (h : measured b a z X f) (hw : Realization S b a z Q)
    (hS : IsRawField S) (B : Reflection Q) (hD : 0 ≤ D)
    (hx : ∀ᶠ n in atTop, negative (X n))
    (hs : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, square (b n) (X n) ≤ D^2+ε) :
    Bounded B.vector f D := by
  intro c
  let Z (n : ℕ) := value (a n) (z n)
  have hz (n : ℕ) (p : Probe) : Continuous (Z n p) := continuous_value _ _ _
  have hp : ∀ᶠ n in atTop, Positive (combine (Z n) c) := by
    refine positive_combine (Z := Z) (fun p => ?_) c
    filter_upwards [eventually_local z p hw.fine] with n hn
    obtain ⟨A,hA,hs⟩ := hn
    exact ⟨A,fun x hx => hA hx,hs⟩
  let ν := fun n => XY.freeState (b n)
  have h₁ := linear_limit (ν := ν) (X := X) (f := f) hz (hx.mono fun _ hn => hn.1) h c
  have h₂ := reflected_limit (ν := ν) (v := B.vector) hz (gram hw hS B) c
  apply le_of_sq_le_sq _ (mul_nonneg hD (norm_nonneg _))
  rw [mul_pow]
  have ht : Tendsto (fun ε : ℝ => (D^2+ε)*‖Finsupp.linearCombination ℂ B.vector c‖^2)
      (𝓝[>] 0) (𝓝 (D^2*‖Finsupp.linearCombination ℂ B.vector c‖^2)) := by
    have hc : Continuous (fun ε : ℝ => (D^2+ε)*‖Finsupp.linearCombination ℂ B.vector c‖^2) :=
      (continuous_const.add continuous_id).mul continuous_const
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine le_of_tendsto_of_tendsto (h₁.norm.pow 2) (h₂.const_mul (D^2+ε)) ?_
  filter_upwards [hx,hp,hs ε hε] with n hn hpn hsn
  have hc := continuous_combine (hz n) c
  have hpos := positive_norm (b n) hc hpn
  obtain ⟨A,hA,ha⟩ := hpn
  obtain ⟨hu,T,hT,hd⟩ := hn
  exact (schwarz_form_complex (b n) hT hA hu hc hd ha).trans
    (mul_le_mul_of_nonneg_right hsn hpos)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
