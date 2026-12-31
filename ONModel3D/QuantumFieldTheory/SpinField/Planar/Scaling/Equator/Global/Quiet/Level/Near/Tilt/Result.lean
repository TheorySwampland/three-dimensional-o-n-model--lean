module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The tilted disturbance gives upper and lower bounds around
one trace reading. Centering changes the unnormalized amplitude
by a scalar, which drops out of the normalized state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt

open Critical Critical.Interaction Filter MeasureTheory Real NonGaussian UniqueCFT.Modular
open Planar.Recovery.Plane (space future mirror_preserving)
open Planar.Recovery.Strong.Magnetic (info)
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable)
open NormedSpace (normalize norm_normalize normalize_smul_of_pos)
open Polar (exponential doubled_tame)
open scoped Topology InnerProductSpace

def error (A t : ℝ) := 5000000000*(1+18*(allowance*A^4))^2*t

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q P : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H}
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {x y v : Lp ℝ 2 Q.toMeasure} {u : Field 2 → ℝ}
    {he : MemLp (fun w => exp (y w)) 2 Q.toMeasure}
    {A C σ τ t r : ℝ}

omit [CompleteSpace H] in
theorem centered (hy : J (expVector he) ≠ 0)
    (hu : MemLp (fun w => exp (y w)*exp (u w)) 2 Q.toMeasure)
    (hv : MemLp (fun w => exp (v w)) 2 Q.toMeasure)
    (hs : ∀ᵐ w ∂Q.toMeasure, y w + u w = r + v w) :
    normalize (wave J he hu) = normalize (J (expVector hv)) := by
  have hl : lift hu = (exp r : ℂ) • lift hv := by
    apply Lp.ext
    filter_upwards [lift_ae hu,lift_ae hv,Lp.coeFn_smul (exp r : ℂ) (lift hv),hs]
      with w hu' hv' hh he'
    rw [hu',hh,Pi.smul_apply,hv',← exp_add,he',exp_add,Complex.ofReal_mul,smul_eq_mul]
  rw [wave,hl,map_smul,map_smul,Complex.coe_smul,
    normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),normalize_smul_of_pos (exp_pos r)]
  rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn in
theorem result (hL : Law J P y) (hy : J (expVector he) ≠ 0)
    {b : ℕ → ℝ} {B : ℕ → Field 2 → ℝ}
    (hB : ∀ n, TraceAction M J (b n) (B n))
    (hτ : 0 < τ) (hb : ∀ n, Tame Q.toMeasure rate τ (Dyson.reading (hB n)))
    (hx : Tendsto (fun n => Dyson.reading (hB n)) atTop (𝓝 x)) (hr : Dyson.sweep ht x = y)
    (hΩ : J (Planar.Recovery.Plane.vacuum Q) = Ω)
    (hg : AngleReach J (standard h h') ht) (hm : Approximable M)
    (hσ : 0 < σ) (hv : Tame Q.toMeasure rate σ v)
    (hvf : AEStronglyMeasurable[info future] (⇑v) Q.toMeasure)
    (ho : Prepares M Ω (normalize (J (expVector (hv.exp_mem rate_pos hσ)))) C)
    (hA : 1 ≤ A) (ht₁ : 0 < t) (ht₂ : t ≤ 1)
    (hu : MemLp (fun w => exp (y w)*exp (u w)) 2 Q.toMeasure)
    (hf : AEStronglyMeasurable[info future] u Q.toMeasure)
    (hc : ∀ᵐ w ∂Q.toMeasure, y w + u w = r + v w)
    (hw : 1 ≤ ‖wave J he hu‖) (hu' : Tame P.toMeasure rate A u)
    (hs : Sectors M J P ht y u A)
    (hi : Integrable (fun w => (exp (u w)-1)^2) P.toMeasure)
    (hd : (∫ w, (exp (u w)-1)^2 ∂P.toMeasure) ≤ (t^15/2)^2) :
    let ξ := J (expVector (hv.exp_mem rate_pos hσ))
    let η := J (expVector he)
    let d := exponential (mul_pos zero_lt_two hσ) (doubled_tame (mirror_preserving hν hS hl) hv)
    |Reference.price M Ω (normalize ξ) -
      (2*π*(⟪x,d⟫_ℝ / ‖ξ‖^2) - 2*log ‖η‖)| ≤ error A t := by
  intro ξ η d
  have hp := prepare hL hy hB hτ hb hx hr hΩ hg hA hu hf hw hu' hs
  have he' := distance hL hy hu hf hi hw ht₁ hd
  have hu₁ := norm_normalize (norm_ne_zero_iff.mp (zero_lt_one.trans_le hw).ne')
  have h₁ := entropy hm (norm_normalize hy) hu₁
    (mul_nonneg allowance_pos.le (pow_nonneg (zero_le_one.trans hA) _)) hp ht₁ ht₂ he'
  rw [centered hy hu (hv.exp_mem rate_pos hσ) hc] at hp h₁
  obtain ⟨h₂,h₃⟩ := Reference.bound hν hS ha hl hn hΩ hg hB hτ hb hx hr he hy hσ hv hvf ho hp
  rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
  exact sub_le_iff_le_add.mpr (h₃.trans (add_le_add h₁ le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt
end
