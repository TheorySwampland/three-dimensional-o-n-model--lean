module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Cross.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Five.Splice
import Mathlib.Tactic.FinCases

/-! Real positive atom labels transfer the almost-everywhere five-hole rectangle to the phase ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory Set

/-- The first inner coordinate is grouped with the exterior coordinate on its side of the split. -/
def splitPair (high : Bool) : Set (Fin 5) :=
  if high then {0,3} else {0,2}

/-- Read the old four-hole table from the finer five-hole coordinates. -/
def evaluate {X : Type*} (t : Table) (B : X → X → ℕ) (A C D : X → ℕ) : Set (Fin 5 → X) :=
  {p | t ![B (p 0) (p 1), A (p 2), C (p 3), D (p 4)] = true}

private theorem splice_low {X : Type*} (x y a b d x' y' a' b' d' : X) :
    splice (splitPair false) ![x,y,a,b,d] ![x',y',a',b',d'] = ![x,y',a,b',d'] := by
  funext i
  fin_cases i <;> simp [splice, splitPair]

private theorem splice_high {X : Type*} (x y a b d x' y' a' b' d' : X) :
    splice (splitPair true) ![x,y,a,b,d] ![x',y',a',b',d'] = ![x,y',a',b,d'] := by
  funext i
  fin_cases i <;> simp [splice, splitPair]

private theorem positive_sample {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : Set X} {f : X → Prop} (hA : 0 < μ A) (hf : ∀ᵐ x ∂μ, f x) :
    ∃ x ∈ A, f x := by
  by_contra! hn
  apply hA.ne'
  have ht : ∀ᵐ x ∂μ, x ∉ A := hf.mono fun x hx hx' => hn x hx' hx
  simpa only [ae_iff, not_not, ofPred_mem_eq] using ht

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Fin 4 → Measure Y} {ℓ : Fin 4 → Y → ℕ} [∀ i, IsProbabilityMeasure (P i)]
    {t : Table} {z : Phase}

/-- Positive mass for each exterior label lets the six conull choices be made in the prescribed blocks. -/
theorem cross_of_splice (H : UniqueCompletion (discrete (P := P) (ℓ := ℓ) t)) (hz : Respects t z)
    (high : Bool) (M : Fin 5 → Measure X) (B : X → X → ℕ) (A C D : X → ℕ)
    (x x' y y' : X) (b00 b01 b10 b11 : Atom P ℓ 0)
    (hb00 : B x y = b00.val) (hb01 : B x y' = b01.val)
    (hb10 : B x' y = b10.val) (hb11 : B x' y' = b11.val)
    (hA : ∀ l : Atom P ℓ 1, 0 < M 2 {a | A a = l.val})
    (hC : ∀ k : Atom P ℓ 2, 0 < M 3 {b | C b = k.val})
    (hD : ∀ d : Atom P ℓ 3, 0 < M 4 {e | D e = d.val})
    (hrect : ∀ᵐ a ∂M 2, ∀ᵐ a' ∂M 2, ∀ᵐ b ∂M 3, ∀ᵐ b' ∂M 3, ∀ᵐ d ∂M 4, ∀ᵐ d' ∂M 4,
      let p := ![x,y,a,b,d]
      let q := ![x',y',a',b',d']
      let T := evaluate t B A C D
      p ∈ T → splice (splitPair high) p q ∈ T → splice (splitPair high) q p ∈ T → q ∈ T) :
    z 0 b00.val * (z 0 b10.val)⁻¹ = z 0 b01.val * (z 0 b11.val)⁻¹ := by
  apply cross H hz high b00 b01 b10 b11
  intro l l' k k' e e' h₁ h₂ h₃
  obtain ⟨a,ha,h⟩ := positive_sample (hA l) hrect
  obtain ⟨a',ha',h⟩ := positive_sample (hA l') h
  obtain ⟨b,hb,h⟩ := positive_sample (hC k) h
  obtain ⟨b',hb',h⟩ := positive_sample (hC k') h
  obtain ⟨d,hd,h⟩ := positive_sample (hD e) h
  obtain ⟨d',hd',h⟩ := positive_sample (hD e') h
  change A a = l.val at ha
  change A a' = l'.val at ha'
  change C b = k.val at hb
  change C b' = k'.val at hb'
  change D d = e.val at hd
  change D d' = e'.val at hd'
  have hsource : ![x,y,a,b,d] ∈ evaluate t B A C D := by
    simpa [evaluate, discrete, hb00, ha, hb, hd] using h₁
  cases high with
  | false =>
    simp only [splice_low] at h
    have hpq : ![x,y',a,b',d'] ∈ evaluate t B A C D := by
      simpa [evaluate, discrete, hb01, ha, hb', hd'] using h₂
    have hqp : ![x',y,a',b,d] ∈ evaluate t B A C D := by
      simpa [evaluate, discrete, hb10, ha', hb, hd] using h₃
    simpa [evaluate, discrete, hb11, ha', hb', hd'] using h hsource hpq hqp
  | true =>
    simp only [splice_high] at h
    have hpq : ![x,y',a',b,d'] ∈ evaluate t B A C D := by
      simpa [evaluate, discrete, hb01, ha', hb, hd'] using h₂
    have hqp : ![x',y,a,b',d] ∈ evaluate t B A C D := by
      simpa [evaluate, discrete, hb10, ha, hb', hd] using h₃
    simpa [evaluate, discrete, hb11, ha', hb', hd'] using h hsource hpq hqp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
