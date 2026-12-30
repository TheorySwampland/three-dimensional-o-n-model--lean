module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Reflect

/-! Relative motion of bounded complex readings across two planes.
Taking real or imaginary components commutes with the lattice shifts. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along


open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stiffness.Markov (upper lower)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)
open Stress.Fixed.Construction.Transfer (reflect)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {ι : Type*} {U : Ultrafilter ι} {a : ι → ℝ}
    {k j : Fin 3} {l u : ι → ℤ} {d B : ℝ}
    {F G : ι → Ω → ℂ} {r : ℝ → ι → ℤ}

/-- A uniform bound for every real component used in a complex observation. -/
def Supported (ν : ProbabilityMeasure Ω) (k : Fin 3) (n : ℤ) (A : Set Site)
    (B : ℝ) (X : Ω → ℂ) : Prop :=
  Continuous X ∧ ∀ T : ℂ →L[ℝ] ℝ, (∀ z, |T z| ≤ ‖z‖) →
    IsLocalL2 ν.toMeasure A (T ∘ X) ∧
      reflect (Normal.axis k) ν.toMeasure (2*n) (T ∘ X) (T ∘ X) ≤ B

def flight (j : Fin 3) (n : ℤ) : Ω → Ω := QFTInfra.LatticeMaximalCorrelation.translate (Pi.single j (2*n))

theorem continuous_flight (j : Fin 3) (n : ℤ) : Continuous (flight j n) :=
  continuous_pi fun _ => continuous_apply _

theorem flight_inverse (j : Fin 3) (n : ℤ) (σ : Ω) :
    flight j (-n) (flight j n σ) = σ := by
  funext z
  change σ (Pi.single j (2*n) + (Pi.single j (2*(-n)) + z)) = σ z
  rw [← add_assoc,← Pi.single_add,← mul_add,add_neg_cancel,mul_zero,Pi.single_zero,zero_add]

@[simp] theorem flight_zero (j : Fin 3) (σ : Ω) : flight j 0 σ = σ := by
  funext z
  change σ (Pi.single j (2*0) + z) = σ z
  simp

@[simp] theorem flight_add (j : Fin 3) (n m : ℤ) (σ : Ω) :
    flight j n (flight j m σ) = flight j (m+n) σ := by
  funext z
  change σ (Pi.single j (2*m) + (Pi.single j (2*n) + z)) = σ (Pi.single j (2*(m+n)) + z)
  rw [← add_assoc,← Pi.single_add,← mul_add]

include hν in
theorem cross (hkj : k ≠ j) (hd : 0 < d) (hb : 0 ≤ B)
    (ha : Tendsto a (U : Filter ι) (𝓝 0)) (hp : ∀ᶠ i in (U : Filter ι), 0 < a i)
    (hg : Tendsto (fun i => a i * ((u i:ℝ)-l i)) (U : Filter ι) (𝓝 d))
    (h : ∀ᶠ i in (U : Filter ι), Supported ν k (l i) (lower k (l i)) B (F i) ∧
      Supported ν k (u i) (upper k (u i)) B (G i))
    (hr : ∀ t, Tendsto (fun i => 2*a i*r t i) (U : Filter ι) (𝓝 t)) :
    Line (U : Filter ι) (fun t i =>
      ∫ σ, F i σ * G i (flight j (r t i) σ) ∂ν.toMeasure) := by
  have hline (T R : ℂ →L[ℝ] ℝ) (ht : ∀ z, |T z| ≤ ‖z‖) (hw : ∀ z, |R z| ≤ ‖z‖) :
      Line (U : Filter ι) (fun t i =>
        ∫ σ, T (F i σ) * R (G i (flight j (r t i) σ)) ∂ν.toMeasure) := by
    obtain ⟨g,hg,_,hl⟩ := reflect_line hν hkj hd hb ha hp hg
      (X := fun i => T ∘ F i) (Y := fun i => R ∘ G i)
      (h.mono fun _ hi => ⟨(hi.1.2 T ht).1,(hi.2.2 R hw).1,(hi.1.2 T ht).2,(hi.2.2 R hw).2⟩)
    exact ⟨g,hg,fun t => hl _ _ (hr t)⟩
  have hre (z : ℂ) : |Complex.reCLM z| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have him (z : ℂ) : |Complex.imCLM z| ≤ ‖z‖ := Complex.abs_im_le_norm z
  refine Line.components (((hline _ _ hre hre).sub (hline _ _ him him)).congr ?_)
    (((hline _ _ hre him).add (hline _ _ him hre)).congr ?_)
  · intro t
    filter_upwards [h] with i hi
    have hf := hi.1.1
    have hv := hi.2.1.comp (continuous_flight j (r t i))
    have hi := (hf.mul hv).integrable_of_hasCompactSupport (.of_compactSpace _) (μ := ν.toMeasure)
    have h₁ := ((Complex.continuous_re.comp hf).mul (Complex.continuous_re.comp hv)).integrable_of_hasCompactSupport (.of_compactSpace _) (μ := ν.toMeasure)
    have h₂ := ((Complex.continuous_im.comp hf).mul (Complex.continuous_im.comp hv)).integrable_of_hasCompactSupport (.of_compactSpace _) (μ := ν.toMeasure)
    refine (integral_sub h₁ h₂).symm.trans (Eq.trans ?_ (integral_re hi))
    exact integral_congr_ae (.of_forall fun σ => (Complex.mul_re (F i σ) _).symm)
  intro t
  filter_upwards [h] with i hi
  have hf := hi.1.1
  have hv := hi.2.1.comp (continuous_flight j (r t i))
  have hi := (hf.mul hv).integrable_of_hasCompactSupport (.of_compactSpace _) (μ := ν.toMeasure)
  have h₁ := ((Complex.continuous_re.comp hf).mul (Complex.continuous_im.comp hv)).integrable_of_hasCompactSupport (.of_compactSpace _) (μ := ν.toMeasure)
  have h₂ := ((Complex.continuous_im.comp hf).mul (Complex.continuous_re.comp hv)).integrable_of_hasCompactSupport (.of_compactSpace _) (μ := ν.toMeasure)
  refine (integral_add h₁ h₂).symm.trans (Eq.trans ?_ (integral_im hi))
  exact integral_congr_ae (.of_forall fun σ => (Complex.mul_im (F i σ) _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along
