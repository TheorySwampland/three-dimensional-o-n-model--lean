module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Normalized
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Limit

/-! Close the set of the half-period vector and three scalar readings
of the initial perturbation. This allows the smoothing and the clipping
limits to be taken successively. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb

open Complex Filter MeasureTheory Set
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem charge_tendsto {B : ℕ → H →L[ℂ] H} {x : ℕ → H} {y z : H}
    (hx : Tendsto x atTop (𝓝 y)) (hB : Tendsto (fun n => B n (x n)) atTop (𝓝 z)) :
    Tendsto (fun n => charge (B n) (x n)) atTop (𝓝 (⟪y,z⟫_ℂ).re) :=
  (continuous_re.tendsto _).comp (hx.inner hB)

def readings (ζ Ω y : H) (B : H →L[ℂ] H) : H × ℝ × ℝ × ℝ :=
  (y,charge B y,charge B ζ,charge B Ω)

variable [CompleteSpace H] {M : VonNeumannAlgebra H} {Ω ζ : H}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

/-- Joint limits of the data of entire perturbations. -/
def attainable (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (ζ : H) : Set (H × ℝ × ℝ × ℝ) :=
  closure {p | ∃ V A W : ℂ → H →L[ℂ] H, Twist h h' (fun z => -V z) A W ∧
    readings ζ Ω (A (Real.pi * I) Ω) (V 0) = p}

theorem attainable_of_strong {V A W : ℕ → ℂ → H →L[ℂ] H} {y : H}
    {B : H →L[ℂ] H} {c : ℝ} (ζ : H)
    (T : ∀ n, Twist h h' (fun z => -V n z) (A n) (W n))
    (hb : ∀ n, ‖V n 0‖ ≤ c) (hB : ∀ x, Tendsto (fun n => V n 0 x) atTop (𝓝 (B x)))
    (hy : Tendsto (fun n => A n (Real.pi * I) Ω) atTop (𝓝 y)) :
    readings ζ Ω y B ∈ attainable h h' ζ := by
  let x := fun n => A n (Real.pi * I) Ω
  have h₁ : Tendsto (fun n => V n 0 (x n)) atTop (𝓝 (B y)) :=
    Words.apply_limit (X := fun n (_ : Unit) => V n 0) (c := fun _ => c) (i := ()) hb hy (hB y)
  have h₂ : Tendsto (fun n => readings ζ Ω (x n) (V n 0)) atTop (𝓝 (readings ζ Ω y B)) :=
    hy.prodMk_nhds ((charge_tendsto (B := fun n => V n 0) hy h₁).prodMk_nhds
      ((charge_tendsto (B := fun n => V n 0) tendsto_const_nhds (hB ζ)).prodMk_nhds
        (charge_tendsto (B := fun n => V n 0) tendsto_const_nhds (hB Ω))))
  exact mem_closure_of_tendsto h₂ (.of_forall fun n => ⟨V n,A n,W n,T n,rfl⟩)

theorem relative_of_attainable {d b : ℝ} (hΩ : ‖Ω‖ = 1) (hz : ζ ≠ 0)
    (ha : (ζ,d,d,b) ∈ attainable h h' ζ) :
    IntegrableOn (integrand (score M (expect (NormedSpace.normalize ζ)) (expect Ω))) (Ioi 0) ∧
      relative M (expect (NormedSpace.normalize ζ)) (expect Ω) =
        2 * Real.pi * (d / ‖ζ‖^2) - 2 * Real.log ‖ζ‖ := by
  obtain ⟨q,hq,hlim⟩ := mem_closure_iff_seq_limit.mp ha
  choose V A W T he using hq
  have hu : Tendsto (fun n => readings ζ Ω (A n (Real.pi * I) Ω) (V n 0)) atTop (𝓝 (ζ,d,d,b)) :=
    hlim.congr fun n => (he n).symm
  exact relative_unnormalized (b := b) T hΩ hz hu.fst_nhds hu.snd_nhds.fst_nhds
    hu.snd_nhds.snd_nhds.fst_nhds hu.snd_nhds.snd_nhds.snd_nhds

theorem relative_of_readings {d b : ℝ} {y : ℕ → H} {B : ℕ → H →L[ℂ] H}
    (hΩ : ‖Ω‖ = 1) (hz : ζ ≠ 0) (ha : ∀ n, readings ζ Ω (y n) (B n) ∈ attainable h h' ζ)
    (hy : Tendsto y atTop (𝓝 ζ)) (h₁ : Tendsto (fun n => charge (B n) (y n)) atTop (𝓝 d))
    (h₂ : Tendsto (fun n => charge (B n) ζ) atTop (𝓝 d))
    (h₃ : Tendsto (fun n => charge (B n) Ω) atTop (𝓝 b)) :
    IntegrableOn (integrand (score M (expect (NormedSpace.normalize ζ)) (expect Ω))) (Ioi 0) ∧
      relative M (expect (NormedSpace.normalize ζ)) (expect Ω) =
        2 * Real.pi * (d / ‖ζ‖^2) - 2 * Real.log ‖ζ‖ :=
  relative_of_attainable (h := h) (h' := h') (b := b) hΩ hz
    (isClosed_closure.mem_of_tendsto (hy.prodMk_nhds (h₁.prodMk_nhds (h₂.prodMk_nhds h₃)))
      (.of_forall ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb
