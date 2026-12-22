module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Value

/-! Expand the real and imaginary coordinates of either harmonic in the two possible charge orientations at each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian

open Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate Topology
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {R : ℕ} {l : ι → Fin 2} {q : ι → Label} {x : ι → Site} {X : ι → Point 2}
    {α : Type*} {f : Filter α} {v : α → ℕ} {η : ℝ}

def side (a : Label) (b : Bool) : Label := if b then a else a.flip

def phase (j : Fin 2) (b : Bool) : ℂ :=
  if j = 0 then 1/2 else if b then -Complex.I/2 else Complex.I/2

def part (j : Fin 2) (z : ℂ) := if j = 0 then z.re else z.im

theorem decompose (j : Fin 2) (z : ℂ) :
    (part j z : ℂ) = phase j true * z + phase j false * conj z := by
  fin_cases j <;> apply Complex.ext <;> simp [phase,part,div_eq_mul_inv] <;> ring

def amplitude (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (a : Label) (u : Site) (σ : SpinConfiguration 2) : ℂ :=
  let z := fun y => XY.point (σ y)
  let S := Label.unit (Real.sqrt (Threshold.axial ν R)) (Qualification.amplitude ν R) a
  (Label.atom u a z : ℂ) / S

theorem amplitude_flip (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (a : Label) (u : Site) (σ : SpinConfiguration 2) :
    amplitude ν R a.flip u σ = conj (amplitude ν R a u σ) := by
  simp only [amplitude,Label.unit_flip,Label.atom_flip,map_div₀,Complex.conj_ofReal]
  rw [← Circle.coe_inv_eq_conj]
  rfl

theorem read_prod (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (x : ι → Site) (σ : SpinConfiguration 2) :
    Word.read ν R q x σ = ∏ i, amplitude ν R (q i) (x i) σ := by
  let z := fun y => XY.point (σ y)
  let ev : XY.Charge Site →* ℂ := ⟨⟨fun p => (p z : ℂ),rfl⟩,fun _ _ => rfl⟩
  rw [Word.read,Word.circle,product,norm,scale,Complex.ofReal_prod]
  simp only [amplitude,Finset.prod_div_distrib]
  exact congrArg (fun u : ℂ => u / _) (map_prod ev (fun i => Label.atom (x i) (q i)) Finset.univ)

def direct (q : ι → Label) (b : ι → Bool) (i : ι) := side (q i) (b i)

def coeff (l : ι → Fin 2) (b : ι → Bool) : ℂ := ∏ i, phase (l i) (b i)

theorem expand [DecidableEq ι] (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (l : ι → Fin 2) (x : ι → Site) (σ : SpinConfiguration 2) :
    (∏ i, part (l i) (amplitude ν R (q i) (x i) σ)) =
      ∑ b : ι → Bool, (coeff l b * Word.read ν R (direct q b) x σ).re := by
  have hu (i : ι) : (part (l i) (amplitude ν R (q i) (x i) σ) : ℂ) =
      ∑ b : Bool, phase (l i) b * amplitude ν R (side (q i) b) (x i) σ := by
    rw [decompose,Fintype.sum_bool]
    simp [side,amplitude_flip]
  rw [← Complex.ofReal_re (∏ i, part (l i) (amplitude ν R (q i) (x i) σ))]
  simp only [Complex.ofReal_prod,hu,Fintype.prod_sum,Finset.prod_mul_distrib,
    Complex.re_sum,coeff,read_prod,direct]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian
end
