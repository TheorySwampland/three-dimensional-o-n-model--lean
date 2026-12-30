module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update

/-! The reading against an outer magnetic word, normalized by its mean.
It is a reading of the inner window, and the angle positivity bounds a
signed sum of its mixed values by its value on a single insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical Stress Stress.Fixed Detect
open Heat (cosine mark)
open Heat.Angle
open NonGaussian.Bridge.Arm (readCharge)
open QFTInfra.Foundation

variable {β b : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : ℕ} {p r x y : Charge Site}

def outer (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : Charge Site) (X : Observable) : ℝ :=
  (∫ σ, X σ * cosine p σ ∂ν.toMeasure) / readCharge ν p - ∫ σ, X σ ∂ν.toMeasure

theorem read_cosine (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : Charge Site) :
    readCharge ν p = ∫ σ, cosine p σ ∂ν.toMeasure := rfl

theorem cosine_mul (p r : Charge Site) (σ : SpinConfiguration 2) :
    cosine p σ * cosine r σ = (cosine (p*r) σ + cosine (p/r) σ)/2 := by
  let z (i : Site) := point (σ i)
  change re (p z) * re (r z) = (re (p z * r z) + re (p z / r z))/2
  rw [real_mul,real_div]
  ring

private theorem integrable_cosine (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : Charge Site) :
    Integrable (cosine s) ν.toMeasure :=
  (cosine s).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem pair_integral (ν : ProbabilityMeasure (SpinConfiguration 2)) (x r : Charge Site) :
    pair (readCharge ν) x r = ∫ σ, cosine x σ * cosine r σ ∂ν.toMeasure := by
  simp only [cosine_mul,pair,read_cosine]
  rw [integral_div,integral_add (integrable_cosine ν _) (integrable_cosine ν _)]

theorem triple_integral (ν : ProbabilityMeasure (SpinConfiguration 2)) (p r x : Charge Site) :
    triple (readCharge ν) p r x = ∫ σ, cosine x σ * cosine r σ * cosine p σ ∂ν.toMeasure := by
  have h (σ) : cosine x σ * cosine r σ * cosine p σ =
      (cosine (p*x) σ * cosine r σ + cosine (p/x) σ * cosine r σ)/2 := by
    rw [mul_right_comm,mul_comm (cosine x σ),cosine_mul p x]
    ring
  have hi (s : Charge Site) : Integrable (fun σ => cosine s σ * cosine r σ) ν.toMeasure :=
    ((cosine s).continuous.mul (cosine r).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [h,triple,pair_integral]
  rw [integral_div,integral_add (hi _) (hi _)]

theorem outer_response : response (readCharge ν) p x = outer ν p (cosine x) := by
  rw [response,outer,pair_integral]
  simp only [mul_comm (cosine p _)]
  rfl

theorem thermal_integral : thermal (readCharge ν) r b x =
    ∫ σ, cosine x σ * (cosine r σ - b) ∂ν.toMeasure := by
  have hi : Integrable (fun σ => cosine x σ * cosine r σ) ν.toMeasure :=
    ((cosine x).continuous.mul (cosine r).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [mul_sub]
  rw [integral_sub hi ((integrable_cosine ν x).mul_const b),integral_mul_const,thermal,
    pair_integral,read_cosine]
  ring

section

variable (ν p)

theorem outer_add {X Y : Observable} (hX : Continuous X) (hY : Continuous Y) :
    outer ν p (X + Y) = outer ν p X + outer ν p Y := by
  have hi (F : Observable) (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ : Integrable (fun σ => X σ * cosine p σ) ν.toMeasure := hi _ (hX.mul (cosine p).continuous)
  have h₂ : Integrable (fun σ => Y σ * cosine p σ) ν.toMeasure := hi _ (hY.mul (cosine p).continuous)
  unfold outer
  simp only [Pi.add_apply,add_mul]
  rw [integral_add h₁ h₂,integral_add (hi _ hX) (hi _ hY)]
  ring

theorem outer_smul (a : ℝ) (X : Observable) : outer ν p (a • X) = a * outer ν p X := by
  unfold outer
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  ring

end

theorem outer_joint : joint (readCharge ν) p r b x =
    outer ν p fun σ => cosine x σ * (cosine r σ - b) := by
  have h : (fun σ => cosine x σ * (cosine r σ - b)) =
      (fun σ => cosine x σ * cosine r σ) + (-b) • ⇑(cosine x) := by
    funext σ
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hc : Continuous fun σ => cosine x σ * cosine r σ :=
    (cosine x).continuous.mul (cosine r).continuous
  rw [h,outer_add ν p hc ((cosine x).continuous.const_smul _),outer_smul,← outer_response,joint,triple_integral,
    pair_integral,outer]
  ring

/-- An outer word far from the window gives a reading there. -/
theorem outer_reader (hν : Row β ν) (hp : DependsOn (cosine p) ((box S : Set Site)ᶜ)) :
    Reader β S (outer ν p) where
  add X Y hX hY := outer_add ν p hX hY
  smul a X _ := outer_smul ν p a X
  update Λ hΛ X hX := by
    have hb := IsBoundedObservable.of_continuous hX
    have h₁ := Detect.integral_gibbsAverage_mul (Λ := Λ) hν.gibbs hb
      (.of_continuous (cosine p).continuous) fun σ η => hp fun u hu => dite_eq_right fun h =>
        hu (Finset.mem_coe.mpr (hΛ h))
    have h₂ := Detect.integral_gibbsAverage_mul (Λ := Λ) hν.gibbs hb
      (Y := fun _ => 1) (.of_continuous continuous_const) fun _ _ => rfl
    simp only [mul_one] at h₂
    rw [outer,h₁,h₂,outer]

/-- The placement of an insertion on the two copies, in terms of the reading. -/
theorem outer_placement : placement (readCharge ν) p r b x y =
    (∫ σ, cosine x σ ∂ν.toMeasure) * outer ν p (fun σ => cosine y σ * (cosine r σ - b)) -
      (∫ σ, cosine x σ * (cosine r σ - b) ∂ν.toMeasure) * outer ν p (cosine y) := by
  rw [placement,outer_joint,thermal_integral,outer_response,read_cosine]

theorem angle_square {J : Type} [Fintype J] (hν : Row β ν) (p r : Charge Site) (b : ℝ)
    (hp : 0 < readCharge ν p) (s : J → Charge Site) (c : J → ℝ) :
    linear (readCharge ν) p r b s c ^ 2 ≤
      outer ν p (cosine r) / 2 * square (readCharge ν) p r b s c := by
  have hb : 0 ≤ β := (coupling_pos β).le
  have h (u : ℝ) := free_centered b hb zero_le_one p r s c u
  simp only [← hν.state,one_mul] at h
  have hm : mark (readCharge ν) p r / readCharge ν p = outer ν p (cosine r) := by
    rw [← outer_response,response,mark,pair]
    field_simp
  rw [hm] at h
  have hd := discrim_le_zero (a := square (readCharge ν) p r b s c)
    (b := 4 * linear (readCharge ν) p r b s c) (c := 2 * outer ν p (cosine r))
    fun u => (h u).trans_eq (by ring)
  unfold discrim at hd
  linarith only [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
