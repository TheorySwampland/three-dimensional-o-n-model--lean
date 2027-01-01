module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The centered tangent term of the full modular difference vanishes. -/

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

local notation "F" => delta W G.vacuum c b i o

theorem zero (m : Refined.Surface.State G y s)
    (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1) (p : Pair W κ c b δ i o)
    (h : Both I O x G.vacuum) (hx : ‖x‖ = 1) (he : ⟪G.vacuum,x⟫_ℂ = 0) :
    response F G.vacuum x = 0 := by
  obtain ⟨l,h₀⟩ := Local.ladder m p
  have l' := l.dual (UniqueCFT.Entropy.PulseWord.Algebra.vacuum hΩ) h₀
  have hh {z : H} (hz : ‖z‖ = 1) (ho : ⟪G.vacuum,z⟫_ℂ = 0) (hv : Both I O z G.vacuum) :
      Tendsto (fun t : ℝ => F (G.vacuum+(t:ℂ) • z)/t) (𝓝[>] 0) (𝓝 0) :=
    Label.response l.first l.last l.disk l'.disk hΩ hz ho (mono hv.1 l.last)
      (mono hv.2 l'.last)
  have hn : Both I O (-x) G.vacuum := by simpa using h.smul (-1)
  have ht := ((hh hx he h).sub (hh (by rwa [norm_neg]) (by rw [inner_neg_right,he,neg_zero]) hn)).div_const 4
  rw [sub_zero,zero_div] at ht
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hp := positive m hr hΩ p h ht
  rw [response] at hp
  change response F G.vacuum x = (F (G.vacuum+(t:ℂ) • x)/t - F (G.vacuum+(t:ℂ) • (-x))/t)/4
  rw [smul_neg,← sub_eq_add_neg,← sub_div,div_right_comm]
  exact ((div_eq_iff ht.ne').mpr (hp.trans (mul_comm t _))).symm

theorem centered (m : Refined.Surface.State G y s)
    (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1) (p : Pair W κ c b δ i o)
    (h : Both I O x G.vacuum) (he : ⟪G.vacuum,x⟫_ℂ = 0) :
    response F G.vacuum x = 0 := by
  by_cases hx : x = 0
  · simp [hx,response]
  have hp := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hw := h.smul ((‖x‖⁻¹:ℝ):ℂ)
  have hn : ‖((‖x‖⁻¹:ℝ):ℂ) • x‖ = 1 := by
    rw [Complex.ofReal_inv]
    exact norm_direction hx
  have hz := zero m hr hΩ p hw hn (by rw [inner_smul_right,he,mul_zero])
  rw [positive m hr hΩ p h hp] at hz
  exact (mul_eq_zero.mp hz).resolve_left hp.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent
end
