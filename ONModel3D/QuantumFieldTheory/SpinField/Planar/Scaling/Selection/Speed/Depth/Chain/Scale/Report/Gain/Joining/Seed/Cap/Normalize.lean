module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Probe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalize the exterior reading by any convenient finite bound.
This bound may grow with depth. It cancels in the final estimate
for the raw density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical Scaling
open Planar.Recovery
open Recovery.Cell (Row atom read information)
open Recovery.Strong.Mesh (field)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {b : ℕ → Cut} {Y : ℕ → Ω → ℝ} {j : ℕ} {D : ℝ}

open QFTInfra.Foundation
variable {A B : ℕ → Set Site} {U : Set (Point 2)} {μ : FieldLaw 2}

open Real (exp)
open Reference
open Recovery.Layer.Match
open Shield.Frontier (Bounded)
open Spherical.Pressure (Tower)
variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {r C H Δ : ℝ} {m K n : ℕ} {u Z p c : ℝ}

def boxCost (B : ℝ) (n : ℕ) := Real.sqrt (B*exp n)

def common (G : (Probe → ℝ) → ℝ) (μ : FieldLaw 2) (Δ : ℝ) :=
  ∫ ω, G (Reflection.read (reflectedAt Δ) ω) * G (Reflection.read direct ω) ∂μ.toMeasure

def cutoff (G : (Probe → ℝ) → ℝ) (p : ℝ) : (Probe → ℝ) → ℝ := fun ω => G ω / p

theorem cutoff_bound {G : (Probe → ℝ) → ℝ} (hp : 0 < p) (hm : Measurable G)
    (hg : ∀ x, G x ∈ Set.Icc (0:ℝ) p) : Bounded (cutoff G p) :=
  ⟨hm.div_const _,fun x => div_nonneg (hg x).1 hp.le,fun x => div_le_one_of_le₀ (hg x).2 hp.le⟩

theorem cutoff_cost {G : (Probe → ℝ) → ℝ} (_hp : 0 < p) (hH : 0 < H)
    (hg : common G μ Δ ≤ H*exp n*Z^2) :
    4*common (cutoff G p) μ Δ ≤ (2*boxCost H n*Z/p)^2 := by
  have he : common (cutoff G p) μ Δ = common G μ Δ / p^2 := by
    simp only [common,cutoff,div_mul_div_comm,← sq,integral_div]
  rw [he,div_pow,← mul_div_assoc,mul_pow,mul_pow,boxCost,Real.sq_sqrt (by positivity)]
  norm_num
  exact div_le_div_of_nonneg_right
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 4))
    (sq_nonneg _)

theorem tables (hp : 0 < p) (hH : 0 < H) (hu : 0 ≤ u) (hk : 8*K*u ≤ 1)
    (w : Tower V m r C c) (x : ∀ i, V i)
    (hx : ∀ i < m, x (i+1) = w.T i (x i)) (hs : ∀ i ≤ m, ‖x i‖ ≤ r+r)
    (hpos : Sphere.Positive μ Δ) (hc : Stress.ConformalLaw μ Δ)
    (h₀ : 0 ∉ U) (hU : ∀ y ∈ U, Critical.Interaction.radius y < 1)
    (hb : Recovery.Block.Generates U μ b)
    {G : (Probe → ℝ) → ℝ} (hm : Measurable G) (hg : ∀ x, G x ∈ Set.Icc (0:ℝ) p)
    (hd : Retained (scalar w x) K m u H 0 n 1 (common G μ Δ : ℂ))
    (hq : ∀ j (r : Row j),
      Tendsto (fun i => ∫ σ in atom b j (field S z (a i)) r, Y i σ ∂ν.toMeasure)
        atTop (𝓝 (∫ ω in {ω | Cell.read b j ω = r},
          cutoff G p (Reflection.read (reflectedAt Δ) ω) ∂μ.toMeasure))) :
    Tables ν S z a μ b Y (2*boxCost H n*w.Z 0 (x 0)/p) := by
  have he := cutoff_cost hp hH (hd.bound w x hx hs hH.le hu hk)
  exact (probe hpos hc h₀ hU hb (cutoff_bound hp hm hg) he).tables hq

theorem cancellation (hp : 0 < p) (hz : 0 < Z) (d : ℝ) :
    (d*p/Z)*(3*(2*boxCost H n*Z/p)) = d*6*boxCost H n := by
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
