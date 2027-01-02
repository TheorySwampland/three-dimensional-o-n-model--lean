module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Contribution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! One geometric estimate for all signed periods at each homogeneous order. Only finitely many coefficient bounds are needed at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {X G E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ} {θ : ℝ}

variable {H V U : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Y : ℤ → H →L[ℝ] G →L[ℝ] V} (L : V →L[ℝ] U)
local notation "Col" => Flow.Column X G
local notation "Lines" => Both (Flow.Column X G)
local notation "Out" => X →L[ℝ] U

variable {A : Family ℕ X H} {Z : ℤ → Family ℕ X (Flow.Column X G)}
    {S : Family ℕ X (Both (Flow.Column X G))}

private theorem homogeneous {P : Family ℕ X G} (hP : BoundedCoeff l P) :
    ∃ c : ℕ → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, ∀ᶠ s in l, ∀ x : X, ‖P s i (fun _ => x)‖ ≤ c i * ‖x‖^i := by
  choose c hc h using fun i => (hP i).exists_pos
  refine ⟨c,hc,fun i => ?_⟩
  filter_upwards [(h i).bound] with s hs x
  rw [norm_one,mul_one] at hs
  exact (Meet.term_bound P i (fun _ => x) s).trans
    (mul_le_mul_of_nonneg_right hs (by positivity))

theorem price {τ C : ℝ} (ht : 0 < θ) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hY : ∀ j, ‖Y j‖ ≤ C * τ^j.natAbs) (hA : BoundedCoeff l A)
    (hS : BoundedCoeff l S) (hs : ∀ s n x j, branch j (S s n x) = θ^j.natAbs • Z j s n x)
    (n : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ᶠ s in l, ∀ x j,
      ‖contribution L Y A Z s n x j‖ ≤ D * (τ/θ)^j.natAbs * ‖x‖^n := by
  obtain ⟨a,ha,ha'⟩ := homogeneous hA
  obtain ⟨b,hb,hb'⟩ := homogeneous hS
  refine ⟨∑ i ∈ range (n+1), C * ‖L‖ * a i * b (n-i),sum_nonneg fun i _ => ?_,?_⟩
  · have := ha i
    have := hb (n-i)
    positivity
  filter_upwards [(eventually_all_finset (range (n+1))).mpr (fun i _ => ha' i),
    (eventually_all_finset (range (n+1))).mpr (fun i _ => hb' (n-i))] with s hu hv x j
  rw [contribution,sum_mul,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← packet_value L ht hs A s n x i j]
  have ha₀ := ha i
  have hb₀ := hb (n-i)
  have hx : ‖x‖^n = ‖x‖^i * ‖x‖^(n-i) := by
    rw [← pow_add,Nat.add_sub_of_le (mem_range_succ_iff.mp hi)]
  refine (packet_norm L ht j _ _).trans ?_
  calc
    _ ≤ C * τ^j.natAbs * (θ^j.natAbs)⁻¹ * ‖L‖ *
        (a i * ‖x‖^i) * (b (n-i) * ‖x‖^(n-i)) := by
      gcongr
      · exact hY j
      · exact hu i hi x
      · exact hv i hi x
    _ = _ := by rw [hx,div_pow,div_eq_mul_inv]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
