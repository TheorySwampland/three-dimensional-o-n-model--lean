module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Reality.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Probe

/-! A fixed source vector has zero imaginary response because reflection interchanges the two imaginary perturbations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Reality

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Mix (direction norm_direction)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y : H} {P Q R : VonNeumannAlgebra H} {M : Set ℂ → VonNeumannAlgebra H}
    {C : Conjugation H} {c : ℂ} {b i o u a : ℝ} {step : ℕ → ℝ}

open Complex (I)

omit [CompleteSpace H] in
theorem real_value (hf : C.act Ω = Ω) (hx : C.act x = x)
    {F : H → ℝ} (h : ∀ y, F (C.act y) = F y) :
    Echo.value F Ω x = conj (Echo.value F Ω x) := by
  have hw (y : H) : Echo.weight F (C.act y) = Echo.weight F y := by
    rw [Echo.weight,Echo.weight,C.act.norm_map,normalized,h]
  have he := hw (Ω+(I/2) • x)
  rw [map_add,hf,map_smulₛₗ,hx,map_div₀,Complex.conj_I,map_ofNat,neg_div,neg_smul,
    ← sub_eq_add_neg] at he
  have hz : Local.response (Echo.weight F) Ω ((I/2) • x) = 0 := by
    rw [Local.response,he,sub_self,zero_div]
  rw [Echo.value,hz,Complex.ofReal_zero,mul_zero,sub_zero,Complex.conj_ofReal]

open Critical Critical.Interaction
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Scalar (Test)
variable {Q₀ : FieldLaw 2} {j : space Q₀ →ₗᵢ[ℂ] H} {α : ℝ}

theorem wave (hf : C.act Ω = Ω) (h : Preserves C M)
    (w : Test Q₀ α) (hw : C.act (j w.wave) = j w.wave) :
    Echo.amplitude j Ω (Window.innerForm M Ω u step c b i o) w =
    conj (Echo.amplitude j Ω (Window.innerForm M Ω u step c b i o) w) := by
  have hx : C.act (Fast.vector j w) = Fast.vector j w := by
    rw [Fast.vector,map_smul,map_smulₛₗ,Complex.conj_ofReal,hw]
  have he := real_value hf hx (inner (u := u) (step := step) (c := c)
    (b := b) (i := i) (o := o) hf h)
  rw [Echo.amplitude,map_mul,map_mul,Complex.conj_ofReal,map_ofNat,← he]

def Real (G : Ground H) (j : space Q₀ →ₗᵢ[ℂ] H) : Prop :=
  ∃ C : Conjugation H, C.act G.vacuum = G.vacuum ∧
    (∀ (c : ℝ) (a : Test Q₀ c), C.act (j a.wave) = j a.wave) ∧ Preserves C (planeNet G.net)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Reality
end
