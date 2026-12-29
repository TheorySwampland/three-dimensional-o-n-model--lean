module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Shield
import Mathlib.Tactic.Ring

/-! Quadratic expansion of the unnormalized compact cap response at
fixed observation radius, with an explicit polynomial growth order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical Critical.Interaction MeasureTheory Set
open NonGaussian (betaChi)
open Probe (mean measured)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

theorem compact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ) :
    let M := Rigid.normalizedLaw Q
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ} (hR : 0 < R), 1 ≤ R → ∃ a b c : ℝ,
      ∀ {s : ℝ} (ht : s ∈ Ioc (0:ℝ) 1),
        |measured M Δ ⟨ht.1.le,ht.2⟩ hR * flatMass s - (a + b*s + c*s^2)| ≤ K*R^72*s^3 := by
  intro M
  obtain ⟨hd,hu,hm⟩ := calibrate hν hS hp hQ hs
  obtain ⟨L,hL,hb⟩ := budget hu hm hd
  obtain ⟨C,hC,hc⟩ := shape hd
  obtain ⟨K,hK,h⟩ := estimate
  have hL' := zero_lt_one.trans_le hL
  have hC' := zero_lt_one.trans_le hC
  refine ⟨K*(L*C)^8,by positivity,?_⟩
  intro R hR h₁
  obtain ⟨f₁,f₂,u₁,u₂,hx⟩ := hc hR h₁
  let q := roundTest Δ (s := 0) le_rfl hR
  let f₀ := flatTest Δ (s := 0) ⟨le_rfl,zero_le_one⟩
  refine ⟨mean M q f₀,slope M q f₀ f₁ u₁,quadratic M q f₀ f₁ f₂ u₁ u₂,?_⟩
  intro s ht
  have ht' : s ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  obtain ⟨hf,hg,hw,hl⟩ := hx ht'
  have hD : 1 ≤ L*R^3*(C*R^6) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ h₁))
      (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ h₁))
  have he := h (q := q) hm (hb h₁) hR (by positivity) hD ht (Probe.flat_window Δ ht') hw
    hf hg (fun t t' => ⟨(hl t t').1,(hl t t').2,
      Probe.partition_lower hν hS hp hQ (hl t t').1⟩)
  rw [measured,div_mul_cancel₀ _ (flatMass_pos ht').ne']
  dsimp only [q] at he
  rw [sub_sub_cancel] at he
  exact he.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
