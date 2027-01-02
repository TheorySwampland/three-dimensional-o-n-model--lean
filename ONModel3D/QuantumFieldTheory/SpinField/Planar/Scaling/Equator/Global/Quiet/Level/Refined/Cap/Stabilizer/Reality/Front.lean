module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Reality.Reading

/-! Every exterior term, including its relative commutant correction, is invariant when time reflection fixes the algebra of each open region. -/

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

def Preserves (C : Conjugation H) (M : Set ℂ → VonNeumannAlgebra H) :=
  ∀ A, IsOpen A → C.image (M A) = M A

theorem rail (hp : C.image P = P) (hq : C.image Q = Q) :
    C.image (truncateRail Q P) = truncateRail Q P := by
  have he : C.image (truncateRail Q P) = meet (C.image Q) (C.image P.commutant) := by
    ext A
    rfl
  rw [he,C.image_commutant,hp,hq]
  rfl

theorem value (hp : C.image P = P) (hq : C.image Q = Q) (x : H) :
    Read.Mix.value P Q (C.act x) = Read.Mix.value P Q x := by
  by_cases hx : x = 0
  · simp [hx,Read.Mix.value_zero]
  have he := C.mutual_eq (norm_direction hx) P Q
  rw [hp,hq] at he
  rw [Read.Mix.value,Read.Mix.value,C.act.norm_map,normalized,he]

theorem exterior (hf : C.act Ω = Ω) (hp : C.image P = P) (hq : C.image Q = Q) (x : H) :
    Form.exterior P Q (C.act x) Ω = Form.exterior P Q x Ω := by
  have hh : C.image Q.commutant = Q.commutant := by rw [C.image_commutant,hq]
  rw [Form.exterior,Form.exterior,value hp hh,reading hf hp,reading hf hq,
    reading hf (rail hp hq)]

theorem front (hf : C.act Ω = Ω) (h : Preserves C M) (x : H) :
    Window.front M (C.act x) Ω c b i o = Window.front M x Ω c b i o := by
  have hp (r : ℝ) := h (ball c r) isOpen_ball
  unfold Window.front Window.head Local.rail
  rw [exterior hf (hp i) (hp b),exterior hf (hp b) (hp o),exterior hf (hp i) (hp o),
    C.act.norm_map,reading hf (h ∅ isOpen_empty)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Reality
end
