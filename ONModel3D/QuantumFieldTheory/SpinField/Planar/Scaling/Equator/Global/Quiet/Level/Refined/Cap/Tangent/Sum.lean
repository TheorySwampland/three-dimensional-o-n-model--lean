module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Both
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The modular difference of the two heads respects every two-term decomposition on the common prepared domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent


open Filter MeasureTheory Set Real Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Corner.Mix (Admissible Together)
open Cap.Local (Ladder response)
open Cap.Window (head front rear)
open Read.Mix (direction norm_direction)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x y z w Ω : H} {P Q R B : VonNeumannAlgebra H} {t s b i o : ℝ}
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ}

local notation "Rate" => Corner.Approx.Rate

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s
local notation "I" => W (ball c i)
local notation "D" => W (ball c b)
local notation "O" => W (ball c o)
variable {κ δ : ℝ}

variable [TopologicalSpace.SeparableSpace H]

def delta (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (c : ℂ) (b i o : ℝ) (x : H) :=
  front M x Ω c b i o - rear M x Ω c b i o

local notation "F" => delta W G.vacuum c b i o

omit [TopologicalSpace.SeparableSpace H] in
theorem scale (ht : 0 < t) :
    delta M Ω c b i o ((t:ℂ) • x) = t^2 * delta M Ω c b i o x := by
  unfold delta front rear
  rw [Label.scale _ _ _ ht,Label.scale _ _ _ ht,mul_sub]

theorem sum (m : Refined.Surface.State G y s)
    (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1) (p : Pair W κ c b δ i o)
    {u v : H} (hx : Both I O x G.vacuum) (hz : Both I O z G.vacuum)
    (hu : Both I O u G.vacuum) (hv : Both I O v G.vacuum)
    (h : ∀ A : H →L[ℂ] H, expect x A + expect z A = expect u A + expect v A) :
    F x + F z = F u + F v := by
  obtain ⟨l,h₀⟩ := Local.ladder m p
  have q := UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ
  have l' := l.dual q h₀
  have h₁ := hx.ready m hr hΩ p
  have h₂ := hz.ready m hr hΩ p
  have h₃ := hu.ready m hr hΩ p
  have h₄ := hv.ready m hr hΩ p
  have he := l.sum q (fun a _ => h a) h₁.1 h₂.1 h₃.1 h₄.1
  have hf := l'.sum q (fun a _ => h a) h₁.2 h₂.2 h₃.2 h₄.2
  unfold delta front rear head
  linarith only [he,hf]

theorem positive (m : Refined.Surface.State G y s)
    (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1) (p : Pair W κ c b δ i o)
    (hx : Both I O x G.vacuum) (ht : 0 < t) :
    response F G.vacuum ((t:ℂ) • x) = t * response F G.vacuum x := by
  have h₁ := Both.vacuum I O hΩ
  have h₂ := hx.smul (t:ℂ)
  have h₃ := sum m hr hΩ p (h₁.add h₂) ((h₁.sub hx).smul (√t:ℂ))
    (h₁.sub h₂) ((h₁.add hx).smul (√t:ℂ)) (by
      intro a
      rw [Read.Mix.expect_smul,Read.Mix.expect_smul,← Complex.ofReal_pow,sq_sqrt ht.le]
      simp only [expect_apply,map_add,map_sub,map_smul,inner_add_left,inner_sub_left,
        inner_add_right,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
      ring)
  rw [scale (sqrt_pos.mpr ht),scale (sqrt_pos.mpr ht),sq_sqrt ht.le] at h₃
  unfold response
  linarith only [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent
end
