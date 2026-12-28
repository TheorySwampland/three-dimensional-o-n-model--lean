module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Footprint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Local

/-! Two centers farther apart than sixty-four cell widths cannot
use the same sensor or the same private height coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

open scoped Classical

variable {I : Type} {S : Finset Site} {c v u : Site} {L r : ℕ}
    {N : Nets} {ω : Nets.Sample} {i j : Nets.Label}

def Near (c : Site) (L : ℕ) (v : Site) (z : Point 2) : Prop :=
  ‖Grid.embed (center c L v) - z‖ ≤ 21 * width L

theorem near_of_meets (h : N.length j.1 ≤ width L)
    {x : Site} (hx : x ∈ N.footprint r ω j) (hv : x ∈ ball c L v 3) :
    Near c L v (N.point ω j) := by
  have hn := (mem_move_box ..).mp hv
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hn
  have hm := norm_sub_le_norm_sub_add_norm_sub (Grid.embed (center c L v))
    (Grid.embed x) (N.point ω j)
  rw [norm_sub_rev _ (Grid.embed x),← Grid.embed_sub,Grid.norm_embed] at hm
  have hl : (L : ℝ) ≤ width L := by exact_mod_cast (show L ≤ width L by unfold width; omega)
  unfold Near
  linarith only [h,hn,hm,(N.mem_footprint.mp hx).2,hl,Nat.cast_nonneg (α := ℝ) (width L)]

theorem points_apart {x y : Point 2} (hv : Near c L v x) (hu : Near c L u y)
    (h : 64 < ‖v - u‖) : 16 * (width L : ℝ) < ‖x - y‖ := by
  have h₀ := norm_sub_le_norm_sub_add_norm_sub (Grid.embed (center c L v)) x
    (Grid.embed (center c L u))
  rw [← Grid.embed_sub,Grid.norm_embed,← dist_eq_norm,center_dist] at h₀
  have h₁ := norm_sub_le_norm_sub_add_norm_sub x y (Grid.embed (center c L u))
  rw [norm_sub_rev y (Grid.embed (center c L u))] at h₁
  have h₂ : 0 < (width L : ℝ) := Nat.cast_pos.mpr (width_pos L)
  have he := mul_lt_mul_of_pos_left h h₂
  unfold Near at hv hu
  linarith only [hv,hu,h₀,h₁,h₂,he]

theorem point_delta (N : Nets) (ω : Nets.Sample) (b : Bool) (x y : Site)
    (hD : 0 < N.D) :
    N.point ω (b,x) - N.point ω (b,y) =
      (N.length b * N.D) • Grid.turn ω.1 (Height.point N.k N.D x - Height.point N.k N.D y) := by
  have hk : 0 < (N.k : ℝ) := Nat.cast_pos.mpr N.k_pos
  have he : N.length b * N.D * ((N.k : ℝ) * N.D)⁻¹ = N.length b / N.k := by field_simp
  rw [Height.point,Height.point,← smul_sub,Grid.turn_smul,smul_smul,he]
  rw [Nets.point,Nets.point,Frame.position,Frame.position,← map_sub,add_sub_add_left_eq_sub]
  rfl

theorem height_apart {b : Bool} {x y : Site} (hD : 0 < N.D)
    (hs : N.length b * N.D ≤ width L)
    (hv : Near c L v (N.point ω (b,x))) (hu : Near c L u (N.point ω (b,y)))
    (h : 64 < ‖v - u‖) (w : Point 2) :
    8 ≤ ‖(Height.point N.k N.D x - w) - (Height.point N.k N.D y - w)‖ := by
  rw [sub_sub_sub_cancel_right]
  have hp := mul_pos (N.length_pos b) hD
  have hd := points_apart hv hu h
  rw [point_delta N ω b x y hD,norm_smul,Real.norm_of_nonneg hp.le] at hd
  have hg := mul_le_mul_of_nonneg_left
    (Grid.turn_le ω.1 (Height.point N.k N.D x - Height.point N.k N.D y)) hp.le
  have he : (N.length b * N.D) * 8 <
      (N.length b * N.D) * ‖Height.point N.k N.D x - Height.point N.k N.D y‖ := by
    linarith only [hg,hd,hs]
  exact (lt_of_mul_lt_mul_left he hp.le).le

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
