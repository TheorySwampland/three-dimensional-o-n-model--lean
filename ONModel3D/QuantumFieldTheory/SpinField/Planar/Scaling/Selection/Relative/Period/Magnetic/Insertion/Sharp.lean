module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Pass from calibrated finite parts to sharp holes of arbitrary relative sizes after multiplying by all leg units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion


open Filter MeasureTheory Finset
open UniqueCFT.Rigidity.Profile (Vector Config place radialCut radialCut_cutoff radialCut_bound exterior)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε δ : ℝ}

open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
attribute [local instance] jetGroup jetSpace jetComplete

variable {q n : ℕ}
local notation "J" => Jet ℂ n

def times (c : J) : J →L[ℝ] J := (LinearMap.mulLeft ℝ c).toContinuousLinearMap

def halveBy (c : J) : J →L[ℝ] J := (times c).comp ((1/2:ℝ) • ContinuousLinearMap.id ℝ J)

theorem paired_constant (c : J) (z : J) : halveBy c (z + z) = z*c := by
  change c * ((1/2:ℝ) • (z+z)) = _
  rw [← two_smul ℝ,smul_smul,one_div,inv_mul_cancel₀ two_ne_zero,one_smul,mul_comm]

variable {x : Fin q → Vector} {d : Fin q → ℝ} {y : Fin q → Fin 2 → Vector}
    {F θ : Vector → Jet ℂ n} {G : Fin q → Vector → Jet ℂ n}
    {K : Jet ℂ (n+1)} {X Z : Fin q → Jet ℂ (n+1)}
    {r : ℝ} {C : ℕ → Jet ℂ n}

set_option maxHeartbeats 700000 in
theorem sharp (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hf : Admissible x d F (fun z => θ z * Jet.project n K))
    (hg : ∀ i, Admissible (y i) (fun _ => d i) (G i) (fun z => θ z * Jet.project n (X i)))
    (h : Value (fun k => (∫ z, soft x (r^k) F z) +
      q • (C k * Jet.project n K)) (Jet.dot n K))
    (he : ∀ i, Z i ^ 2 * X i = 1)
    (hp : ∀ i, Value (fun k => (∫ z, soft (y i) (r^k) (G i) z) +
      (2:ℕ) • (C k * Jet.project n (X i))) (Jet.dot n (X i))) :
    let P := ∏ i, Jet.project n (Z i)
    let L := halveBy (P * Jet.project n K)
    Tendsto (spherical L x y d (times P ∘ F) (fun i => times (Jet.project n (Z i)^2) ∘ G i))
      (𝓝[>] 0) (𝓝 (Jet.dot n ((∏ i, Z i) * K))) := by
  intro P L
  let B (i) := Jet.project n (Z i)^2
  have hg' (i) : Admissible (y i) (fun _ => d i) (times (B i) ∘ G i) θ := by
    have hh := (hg i).map (times (B i))
    have heq : times (B i) ∘ (fun z => θ z * Jet.project n (X i)) = θ := by
      funext z
      change Jet.project n (Z i)^2 * (θ z * Jet.project n (X i)) = _
      rw [mul_left_comm,← map_pow,← map_mul,he,map_one,mul_one]
    rwa [heq] at hh
  have hL (z) : L (θ z + θ z) = times P (θ z * Jet.project n K) := by
    rw [show L = halveBy (P * Jet.project n K) from rfl,paired_constant,mul_left_comm]
    rfl
  refine hard_limit (hf.map (times P)) hg' hL hr ?_
  have hh := calibrate (F := fun k => ∫ z, soft x (r^k) F z)
    (I := fun i k => ∫ z, soft (y i) (r^k) (G i) z) h he hp
  refine Value.congr hh ?_
  have ht : Tendsto (fun k : ℕ => r^k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2,
      Eventually.of_forall fun _ => pow_pos hr.1 _⟩
  filter_upwards [ht.eventually (hf.read (times P)),ht.eventually
    (eventually_all.mpr (fun i => (hg i).read (times (B i))))] with k h₁ h₂
  rw [smoothReading,h₁]
  change _ = times P _ - L (∑ i, ∫ z, soft (y i) (r^k) (times (B i) ∘ G i) z)
  simp only [h₂]
  change _ = P * _ - P * Jet.project n K * ((1/2:ℝ) •
    ∑ i, B i * (∫ z, soft (y i) (r^k) (G i) z))
  rw [Finset.smul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
