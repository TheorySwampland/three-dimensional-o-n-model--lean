module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Disk.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Complementary caps have equal excess. Reflection takes the
preparation at the complementary radius to the other side of the
algebra. The modular expectation exactly cancels the difference
between the two geometric energy terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction NonGaussian Real
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time.Light.Plane (origin_norm nested_le)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ T r : ℝ}

theorem complementary_radius (r : ℝ) : 2*tan ((π-r)/2) = 4/(2*tan (r/2)) := by
  rw [sub_div,tan_pi_div_two_sub,div_eq_mul_inv (4:ℝ),mul_inv_rev]
  ring

private theorem diameter (hr : r ∈ Ioo 0 π) :
    2*tan (r/2) - 4/(2*tan (r/2)) = -4*cos r / sin r := by
  have hs := sin_pos_of_pos_of_lt_pi (half_pos hr.1) (by linarith only [hr.1,hr.2])
  have hc := cos_pos_of_mem_Ioo (x := r/2) ⟨by linarith only [hr.1,hr.2],by linarith only [hr.2]⟩
  have h₁ : sin r = sin (r/2)*cos (r/2) + cos (r/2)*sin (r/2) := by rw [← sin_add,add_halves]
  have h₂ : cos r = cos (r/2)*cos (r/2) - sin (r/2)*sin (r/2) := by rw [← cos_add,add_halves]
  rw [tan_eq_sin_div_cos,h₁,h₂,mul_comm (cos (r/2)) (sin (r/2)),← two_mul]
  field_simp
  ring

private theorem coefficient (hr : r ∈ Ioo 0 π) (Δ y : ℝ) :
    π * (1 - cos r)^2 / (2*sin r) * (2 * Δ / (3*π) * y) -
      π * (1 - cos (π-r))^2 / (2*sin (π-r)) * (2 * Δ / (3*π) * y) =
    2*π * (((2*tan (r/2) - 4/(2*tan (r/2)))/2) * (Δ/(3*π)*y)) := by
  have hs := sin_pos_of_pos_of_lt_pi hr.1 hr.2
  rw [cos_pi_sub,sin_pi_sub,diameter hr]
  field_simp [Real.pi_pos.ne']
  ring

theorem symmetric (h : Paired G ξ) (he : Energy G ξ F Δ) (hΩ : ‖G.vacuum‖ = 1)
    (hx : ‖ξ T‖ = 1)
    (hp : ∀ b : ℝ, 0 < b → ∃ a, Prepares (planeNet G.net (Metric.ball 0 b)) G.vacuum (ξ T) a)
    (hr : r ∈ Ioo 0 π) :
    excess G ξ F Δ T r = excess G ξ F Δ T (π-r) := by
  obtain ⟨J,hv,hj,hi⟩ := h
  let b := 2*tan (r/2)
  have hb : 0 < b := mul_pos two_pos
    (tan_pos_of_pos_of_lt_pi_div_two (half_pos hr.1) (by linarith only [hr.2]))
  have hb' : 0 < 4/b := by positivity
  obtain ⟨hM,D,hD,h₁⟩ := he T b hb
  obtain ⟨_,h₂⟩ := hp b hb
  obtain ⟨_,h₃⟩ := hp (4/b) hb'
  have h₄ := hi (4/b) hb'
  rw [div_div_cancel₀ (by norm_num : (4:ℝ) ≠ 0)] at h₄
  have hd := Balance.difference J (hj T) hv (hi b hb) h₄ hM hΩ hx h₂ h₃ hD h₁
  dsimp only [b] at hd
  rw [excess,excess,complementary_radius]
  linarith only [coefficient hr Δ (T * deriv F T),hd]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem mirror (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ F Δ => ∀ᶠ T in atTop, ∀ r ∈ Icc (2/5:ℝ) (11/5),
      excess G ξ F Δ T r = excess G ξ F Δ T (π-r)) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  obtain ⟨h,hE⟩ := disk_pair hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hp' := prepares_source hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hΩ : ‖G.vacuum‖ = 1 := origin_norm hν (nested_le U hW) (ht.mono_left hu)
  filter_upwards [eventually_ge_atTop 1] with T hT
  intro u hu'
  exact symmetric h hE hΩ (Sphere.vector_norm r hν hS hp ha hl hd hu (nested_le U hW) ht
    (fun n => Real.exp_neg (t n)) T) (fun b hb => ⟨_,hp' T hT b hb⟩)
    ⟨by linarith only [hu'.1],by linarith only [hu'.2,Real.pi_gt_three]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap
