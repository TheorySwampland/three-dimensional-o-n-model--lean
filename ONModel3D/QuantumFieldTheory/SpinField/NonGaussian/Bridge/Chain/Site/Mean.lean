module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Number
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Graph

/-! The spin mean of a product of windows, double charges and prescribed legs is the normalized reading of the same finite source. Any complex coefficient acts through its real part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Signed Prediction Projection
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean)
open StatisticalMechanics.LayerBridge.Capacity (mean_add mean_const_mul)
open scoped ENNReal ComplexConjugate
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)

/-- The mean of Φ, with any complex coefficient, is read by the number R. -/
def Reads (Φ : (I → Spin 2) → ℂ) (R : ℝ≥0∞) : Prop :=
  Continuous Φ ∧ R ≠ ∞ ∧ ∀ c : ℂ,
    mean (LY.energy g 1) (fun σ => (c * Φ σ).re) = c.re * R.toReal

variable {g} {Φ : (I → Spin 2) → ℂ} {R : ℝ≥0∞}

omit [DecidableEq I] in
theorem reads_term (p n : I → ℕ) :
    Reads g (fun σ => Clone.term 1 p n (XY.points I σ)) (ENNReal.ofReal (Sector.residual g 1 p n)) := by
  have hc : Continuous fun σ : I → Spin 2 => Clone.term 1 p n (XY.points I σ) :=
    (Clone.term 1 p n).continuous.comp (XY.points I).continuous
  have hH := (LY.admits g (1 : I → ℝ)).1
  refine ⟨hc,ENNReal.ofReal_ne_top,fun c => ?_⟩
  have him := Probe.imaginary g 0 1 p n 0
  simp only [pow_zero,one_mul] at him
  have he (σ : I → Spin 2) : (c * Clone.term 1 p n (XY.points I σ)).re =
      c.re * (Clone.term 1 p n (XY.points I σ)).re +
        (-c.im) * (Clone.term 1 p n (XY.points I σ)).im := by
    rw [Complex.mul_re]; ring
  simp only [he]
  rw [mean_add (F := fun σ => c.re * (Clone.term 1 p n (XY.points I σ)).re)
    (G := fun σ => (-c.im) * (Clone.term 1 p n (XY.points I σ)).im) _
    (continuous_const.mul (Complex.continuous_re.comp hc))
    (continuous_const.mul (Complex.continuous_im.comp hc)) hH,mean_const_mul,mean_const_mul,him,
    LY.moment_eq,mul_zero,add_zero,ENNReal.toReal_ofReal (Sector.residual_nonneg ..)]

omit [DecidableEq I] in
theorem Reads.sum {K : Type} (S : Finset K) {a : K → ℝ} (ha : 0 ≤ a)
    {Φ : K → (I → Spin 2) → ℂ} {R : K → ℝ≥0∞} (h : ∀ i, Reads g (Φ i) (R i)) :
    Reads g (fun σ => ∑ i ∈ S, (a i:ℂ) * Φ i σ) (∑ i ∈ S, ENNReal.ofReal (a i) * R i) := by
  classical
  have hH := (LY.admits g (1 : I → ℝ)).1
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using continuous_const,by simp,fun c => ?_⟩
    simp [StatisticalMechanics.LeeYang.mean]
  | insert i S hi ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    obtain ⟨k₁,k₂,k₃⟩ := h i
    have hu : ENNReal.ofReal (a i) * R i ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top k₂
    simp only [Finset.sum_insert hi]
    refine ⟨(continuous_const.mul k₁).add h₁,ENNReal.add_ne_top.mpr ⟨hu,h₂⟩,fun c => ?_⟩
    simp only [mul_add,Complex.add_re,← mul_assoc]
    rw [mean_add (F := fun σ => (c * (a i:ℂ) * Φ i σ).re)
      (G := fun σ => (c * ∑ i ∈ S, (a i:ℂ) * Φ i σ).re) _
      (Complex.continuous_re.comp (continuous_const.mul k₁))
      (Complex.continuous_re.comp (continuous_const.mul h₁)) hH,k₃,h₃,ENNReal.toReal_add hu h₂,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (ha i),Complex.re_mul_ofReal]
    ring

/-- Powers of a single window. -/
theorem Reads.single {a : I → ℝ} (ha : 0 ≤ a) {x : I → (I → Spin 2) → ℂ}
    {Φ : (I → ℕ) → (I → Spin 2) → ℂ} {R : (I → ℕ) → ℝ≥0∞} (h : ∀ p, Reads g (Φ p) (R p))
    (hx : ∀ p i σ, Φ (p + Pi.single i 1) σ = x i σ * Φ p σ) (k : ℕ) (p : I → ℕ) :
    Reads g (fun σ => (∑ i, (a i:ℂ) * x i σ)^k * Φ p σ)
      (lab (fun i => ENNReal.ofReal (a i)) k fun u => R (u+p)) := by
  induction k generalizing p with
  | zero => simpa [lab] using h p
  | succ k ih =>
    have hs := Reads.sum Finset.univ ha fun i => ih (p + Pi.single i 1)
    have he (σ : I → Spin 2) : (∑ i, (a i:ℂ) * x i σ)^(k+1) * Φ p σ =
        ∑ i, (a i:ℂ) * ((∑ i, (a i:ℂ) * x i σ)^k * Φ (p + Pi.single i 1) σ) := by
      simp only [hx]
      rw [pow_succ,mul_assoc,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [he]
    simpa only [lab,add_assoc,add_comm (Pi.single _ 1 : I → ℕ) p] using hs

/-- Powers of a double window. -/
theorem Reads.double {a : I → ℝ} (ha : 0 ≤ a) {x : I → (I → Spin 2) → ℂ}
    {Φ : (I → ℕ) → (I → Spin 2) → ℂ} {R : (I → ℕ) → ℝ≥0∞} (h : ∀ p, Reads g (Φ p) (R p))
    (hx : ∀ p i σ, Φ (p + Occupation.double i) σ = x i σ * Φ p σ) (k : ℕ) (p : I → ℕ) :
    Reads g (fun σ => (∑ i, (a i:ℂ) * x i σ)^k * Φ p σ)
      (dbl (fun i => ENNReal.ofReal (a i)) k fun u => R (u+p)) := by
  induction k generalizing p with
  | zero => simpa [dbl] using h p
  | succ k ih =>
    have hs := Reads.sum Finset.univ ha fun i => ih (p + Occupation.double i)
    have he (σ : I → Spin 2) : (∑ i, (a i:ℂ) * x i σ)^(k+1) * Φ p σ =
        ∑ i, (a i:ℂ) * ((∑ i, (a i:ℂ) * x i σ)^k * Φ (p + Occupation.double i) σ) := by
      simp only [hx]
      rw [pow_succ,mul_assoc,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [he]
    simpa only [dbl,add_assoc,add_comm (Occupation.double _ : I → ℕ) p] using hs

/-- The double charge read by the window ψ. -/
def charge (ψ : I → ℝ) (z : I → Circle) : ℂ := ∑ y, (ψ y:ℂ) * Clone.amplitude 1 z y ^ 2

variable {a ψ b : I → ℝ}

theorem word_value (g : Graph I E) (a ψ b : I → ℝ) (α β m : ℕ) (p n : I → ℕ) :
    word g a ψ b α β m p n 1 / Z g 1 =
      lab (fun i => ENNReal.ofReal (a i)) α fun u => dbl (fun i => ENNReal.ofReal (ψ i)) m fun v =>
        lab (fun i => ENNReal.ofReal (b i)) β fun w =>
          ENNReal.ofReal (Sector.residual g 1 (v+(u+p)) (w+n)) := by
  have he : word g a ψ b α β m p n 1 = Z g 1 *
      lab (fun i => ENNReal.ofReal (a i)) α fun u => dbl (fun i => ENNReal.ofReal (ψ i)) m fun v =>
        lab (fun i => ENNReal.ofReal (b i)) β fun w =>
          ENNReal.ofReal (Sector.residual g 1 (v+(u+p)) (w+n)) := by
    have hs (u v : I → ℕ) : u+v+p = v+(u+p) := by rw [add_comm u v,add_assoc]
    simp only [word,tally,seen,lift,lab_mul,dbl_mul,hs]
  rw [he,mul_comm,ENNReal.mul_div_cancel_right (Z_pos g 1).ne' (Z_top g 1)]

private theorem plus (p n : I → ℕ) (z : I → Circle) (i : I) :
    Clone.term 1 (p + Pi.single i 1) n z = Clone.amplitude 1 z i * Clone.term 1 p n z :=
  Clone.term_left ..

/-- The product of all legs is read by the corresponding word. -/
theorem reads_word (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) (α β m : ℕ) (p n : I → ℕ) :
    Reads g (fun σ => let z := XY.points I σ
      planar a 1 z ^ α * (charge ψ z ^ m * (conj (planar b 1 z) ^ β * Clone.term 1 p n z)))
      (word g a ψ b α β m p n 1 / Z g 1) := by
  rw [word_value]
  have h₁ (p : I → ℕ) := Reads.single hb (x := fun i σ => conj (Clone.amplitude 1 (XY.points I σ) i))
    (fun n => reads_term (g := g) p n) (fun n i σ => Clone.term_right ..) β n
  have h₂ (p : I → ℕ) := Reads.double hψ (x := fun i σ => Clone.amplitude 1 (XY.points I σ) i ^ 2)
    h₁ (fun p i σ => by
      rw [Occupation.double,← add_assoc,Occupation.unit,plus,plus]
      ring) m p
  have h₃ := Reads.single ha (x := fun i σ => Clone.amplitude 1 (XY.points I σ) i)
    h₂ (fun p i σ => by
      rw [plus]
      ring) α p
  simpa only [planar,charge,map_sum,map_mul,Complex.conj_ofReal] using h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
