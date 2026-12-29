module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Shell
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

def side (N : ℕ) : ℝ := 2*(N:ℝ)+1

theorem side_pos (N : ℕ) : 0 < side N := by unfold side; positivity

theorem side_top : Tendsto side atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  unfold side
  linarith [Nat.cast_nonneg (α := ℝ) n]

def node (L : ℕ) (i : Site) : Point 2 := (L:ℝ) • embed i

theorem separated (hL : 0 < L) (i j : Site) :
    ‖i-j‖ ≤ Critical.Interaction.radius (node L i - node L j) := by
  apply le_trans _ (Collision.norm_le_radius _)
  have h : embed (i-j) = embed i - embed j :=
    Stress.Fixed.Construction.Mesh.Grid.embed_sub i j
  rw [node,node,← smul_sub,← h,norm_smul,Real.norm_natCast,embed_norm]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast (show 1 ≤ L from hL))

private theorem distant {d z B : ℝ} (hd : 1 ≤ d) (hb : d ≤ B)
    (hΔ : Δ < 1) (he : 0 < ε) (hz : 0 ≤ z) (h : z * d^(2*Δ) ≤ ε/4) :
    z * (1+d)^2 ≤ ε * B^(2-2*Δ) := by
  have hp : 0 < d := zero_lt_one.trans_le hd
  have hr : (1+d)^2 ≤ (2*d)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ z * (2*d)^2 := mul_le_mul_of_nonneg_left hr hz
    _ = 4*(z*d^(2*Δ)) * d^(2-2*Δ) := by
      rw [mul_assoc 4, mul_assoc z, ← Real.rpow_add hp,show 2*Δ+(2-2*Δ) = 2 by ring,
        Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul (by linarith)
      (Real.rpow_le_rpow hp.le hb (by linarith)) (by positivity) he.le

def movedAt (F : Ambient Q) (L : ℕ) (i : Site) := move (node L i) F

theorem movedAt_norm (F : Ambient Q) (L : ℕ) (i : Site) :
    ‖movedAt s F L i‖ = ‖F‖ := (move _).norm_map F

theorem pointwise (F : interior Q 0 r) (hL : 0 < L) (hΔ : Δ < 1)
    (hv : Tendsto (fun t => normalized G Δ t (inward s 0 r F)) (𝓝[>] 0) (𝓝 0))
    (he : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ n : ℕ, ∀ i ∈ box n, ∀ j ∈ box n,
      |⟪movedAt s F.val L i,movedAt s F.val L j⟫| ≤
        (C + ε * side n ^ (2-2*Δ)) * (contactWeight (i-j))^2 := by
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((decay s F hv (div_pos he (by norm_num : (0:ℝ) < 4))).and (eventually_ge_atTop 1))
  refine ⟨‖F.val‖^2 * (1+(m:ℝ))^2,by positivity,?_⟩
  intro n i hi j hj
  rw [contactWeight,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  obtain ⟨k,hk⟩ := norm_integer (i-j)
  by_cases h : m ≤ k
  · apply le_add_of_nonneg_of_le (by positivity)
    apply distant _ _ hΔ he (abs_nonneg _)
    · rw [hk]
      exact (hm k h).1 _ _ (hk ▸ separated hL i j)
    · rw [hk]
      exact_mod_cast (hm k h).2
    · have hb := mem_box_norm.mp (sub_mem_double_box hi hj)
      push_cast at hb
      exact hb.trans (le_add_of_nonneg_right zero_le_one)
  · have hp := side_pos n
    apply le_add_of_le_of_nonneg _ (by positivity)
    have hn : ‖i-j‖ ≤ m := by rw [hk]; exact_mod_cast (lt_of_not_ge h).le
    apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) (by gcongr) _) (by positivity)
      (by positivity)
    rw [sq]
    simpa only [movedAt_norm] using
      abs_real_inner_le_norm (movedAt s F.val L i) (movedAt s F.val L j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
