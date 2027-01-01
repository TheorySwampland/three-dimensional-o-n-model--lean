module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Ready
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform geometric tail on the real-price continuation gives common scalar jet precision for the two signed analytic paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z Z' : Tilt A} {T : ℕ → Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

variable {a : ℕ} {ρ d : ℝ} {U : ℕ → Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Real (log)
variable {N' L : ℕ} {τ γ : ℝ}

open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

open Quadratic (samples path)
variable {σ : ℝ} {v : A → ℂ → ℂ}

def Tail (T : ℕ → Tilt A) (v : A → ℂ → ℂ) (τ C : ℝ) :=
  ∀ N, ∀ x ∈ (T N).zone, ∀ a, ∀ z ∈ ball (0:ℂ) τ,
    ‖(T N).u x a z - v a z‖ ≤ C*(1/2)^N

omit [Fintype A] [Nonempty A] in
theorem Tail.pair (h : Tail T v τ C) (hc : 0 ≤ C) (hl : N ≤ N')
    {x : Site} (hx : x ∈ (T N).zone) (hx' : x ∈ (T N').zone)
    (hσ : |σ| ≤ 1) (a : A) {z : ℂ} (hz : z ∈ ball 0 (min τ 1)) :
    ‖(samples σ T N).u x a z - (samples σ T N').u x a z‖ ≤
      (2*C+1)*exp (-(log 2)*N) := by
  have he := Quadratic.path_mem hσ hz
  have hn : (1/2:ℝ)^N = exp (-(log 2)*N) := by
    rw [neg_mul,Real.exp_neg,mul_comm,Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<2),
      one_div,inv_pow]
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl) hc
  rw [← hn]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (v a (path σ z)) _).trans ?_
  rw [norm_sub_rev (v a _)]
  refine (add_le_add (h N x hx a _ he) ((h N' x hx' a _ he).trans hp)).trans ?_
  linarith only [show 0 ≤ (1/2:ℝ)^N by positivity]

omit [Fintype A] [Nonempty A] in
theorem Tail.jets (h : Tail T v τ C) (hc : 0 ≤ C) (hd : ∀ i, (T i).Disk η K)
    (hr : 0 < R) (hr' : R < min τ 1) (hη : R < min η 1)
    (hl : N ≤ N') {x : Site} (hx : x ∈ (T N).zone) (hx' : x ∈ (T N').zone)
    (hσ : |σ| ≤ 1) (a : A) (hi : i ≤ k+1) :
    |jet ((samples σ T N).u x a) i - jet ((samples σ T N').u x a) i| ≤
      ((2*C+1)/R^(k+1))*exp (-(log 2)*N) := by
  have hR : R ≤ 1 := hr'.le.trans (min_le_right ..)
  refine (jet_distance ((Quadratic.disk hσ (hd N)).smooth x a)
    ((Quadratic.disk hσ (hd N')).smooth x a) hr hη
    (fun z hz => h.pair hc hl hx hx' hσ a (sphere_subset_ball hr' hz)) i).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_of_le_one hr.le hR hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
