module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical Filter MeasureTheory Stress QFTInfra.Foundation
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Annulus.Symmetry.Physical.Translation (shift)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (flow)
open Thermal.Bond.Single (reciprocalScale)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Letter.Packet.Field.Radial.System Q Δ)
    {r R t : Spacing}
local notation "G" => magneticExtension (normalizedKernel Q)
open Letter.Packet.Field.Radial
open Stress.Fusion.Odd.Layer (normalized)
open Uniqueness.Rank.Radial.Wall.Read (space)
local notation "move" => Annulus.Symmetry.Physical.Translation.shift s

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Pulse.Far (norm_integer)
open OrderedPhase.Longitudinal (contactWeight_sq_sum)

variable {L N : ℕ} {ε : ℝ}

variable {B C : ℝ}

/-- The lattice sum uses the same power of the side length for the local
letter measurement and the magnetic test. -/
def weighed (F : Ambient Q) (L : ℕ) (a : ℕ → Site → ℝ) (N : ℕ) : Ambient Q :=
  side N ^ (Δ-3) • ∑ i ∈ box N, a N i • movedAt s F L i

private theorem square {a : Site → ℝ} (F : Ambient Q)
    (ha : ∀ i ∈ box N, |a i| ≤ B) (hC : 0 ≤ C)
    (hp : ∀ i ∈ box N, ∀ j ∈ box N,
      |⟪movedAt s F L i,movedAt s F L j⟫| ≤ C * (contactWeight (i-j))^2) :
    ‖∑ i ∈ box N, a i • movedAt s F L i‖^2 ≤
      B^2 * C * (26 * side N^4) := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (contactWeight_sq_sum N)
    (mul_nonneg (sq_nonneg B) hC))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [inner_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,mul_assoc (B^2)]
  refine mul_le_mul ?_ (hp i hi j hj) (abs_nonneg _) (sq_nonneg _)
  rw [sq]
  exact mul_le_mul (ha i hi) (ha j hj) (abs_nonneg _) ((abs_nonneg _).trans (ha i hi))

private theorem exponents {d : ℝ} (hd : 0 < d) (Δ C ε B : ℝ) :
    (d^(Δ-3))^2 * (B^2 * (C + ε*d^(2-2*Δ)) * (26 * d^4)) =
      (26*B^2) * (C*d^(-(2-2*Δ)) + ε) := by
  have hm : (d^(Δ-3))^2 * d^4 = d^(-(2-2*Δ)) := by
    rw [sq,← Real.rpow_add hd,← Real.rpow_ofNat d 4,← Real.rpow_add hd]
    congr 1
    ring
  have he : d^(-(2-2*Δ)) * d^(2-2*Δ) = 1 := by
    rw [← Real.rpow_add hd,neg_add_cancel,Real.rpow_zero]
  calc
    _ = (26*B^2) * (C*((d^(Δ-3))^2 * d^4) +
        ε*((d^(Δ-3))^2 * d^4) * d^(2-2*Δ)) := by ring
    _ = _ := by rw [hm,mul_assoc ε,he,mul_one]

theorem weighed_limit (F : interior Q 0 r) (hL : 0 < L) (hΔ : Δ < 1)
    (hv : Tendsto (fun t => normalized G Δ t (inward s 0 r F)) (𝓝[>] 0) (𝓝 0))
    {a : ℕ → Site → ℝ} (ha : ∀ N, ∀ i ∈ box N, |a N i| ≤ B) :
    Tendsto (weighed s F.val L a) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := ε^2 / (26*B^2+1)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos he) (by positivity)
  obtain ⟨C,hC,hp⟩ := pointwise s F hL hΔ hv hδ
  have hm : 26*B^2 * δ < ε^2 := by
    unfold δ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos he]
  have hl := ((((tendsto_rpow_neg_atTop (show 0 < 2-2*Δ by linarith)).comp side_top).const_mul C
    ).add_const δ).const_mul (26*B^2)
  rw [mul_zero,zero_add] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hm)] with N hn
  rw [dist_zero_right]
  refine lt_of_pow_lt_pow_left₀ 2 he.le ?_
  have ht := side_pos N
  rw [weighed,norm_smul_of_nonneg (Real.rpow_nonneg ht.le _),mul_pow]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (square s F.val (ha N) (by have := side_pos N; positivity) (hp N)) (sq_nonneg _)) ?_
  rw [exponents ht]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
