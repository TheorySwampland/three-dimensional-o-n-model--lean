module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Extra
import Mathlib.Tactic.Positivity

/-! Pay the full normalized fee for the second round at any nonempty
set of incoming packets. The singleton case acts by the identity
before applying the common normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

open Registration Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

variable {κ I J : Type} [DecidableEq I] {F : Frame κ} (M : Model F)
    (u : I → Atlas.Space) (s : ℝ)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U)
    (b p D : ℝ) (k : ℕ) (t : Finset J) (site : J → Finset I) (ht : t.Nonempty)

def gather :
    ContinuousMultilinearMap ℝ (fun _ : ↥t => Common E) (Common E) :=
  letI : Nonempty ↥t := ht.to_subtype
  if hs : Subsingleton ↥t then
    letI : Subsingleton ↥t := hs
    ContinuousMultilinearMap.ofSubsingleton ℝ _ _ (Classical.choice ht.to_subtype) (.id _ _)
  else collect M u s (t.biUnion site) S P ↥t

def round :
    ContinuousMultilinearMap ℝ (fun _ : ↥t => Common E) (Common E) :=
  ((extra b p D)⁻¹^t.card * Price.weight b p (4*k) (t.biUnion site).card) •
    gather M u s S P t site ht

variable {b p D}

theorem gather_bound (hD : 1+‖S‖*‖P‖ ≤ D) :
    ‖gather M u s S P t site ht‖ ≤ D*2^t.card := by
  let : Nonempty ↥t := ht.to_subtype
  unfold gather
  split
  · have hu : 1 ≤ D := (le_add_of_nonneg_right (by positivity)).trans hD
    exact (ContinuousMultilinearMap.norm_ofSubsingleton_id_le ..).trans
      (one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ (by norm_num)))
  have he := collect_bound (J := ↥t) M u s (t.biUnion site) S P
  rw [Fintype.card_coe] at he
  exact he.trans (mul_le_mul_of_nonneg_right hD (by positivity))

theorem round_bound (hb : 1 ≤ b) (hp : 0 ≤ p) (hD : 1+‖S‖*‖P‖ ≤ D) :
    ‖round M u s S P b p D k t site ht‖ ≤
      (1/2:ℝ)^t.card * exp (4*(k:ℝ)*∑ j ∈ t, ((site j).card:ℝ)) := by
  have hd : 1 ≤ D := (le_add_of_nonneg_right (by positivity)).trans hD
  have hh := extra_pos hb p hd
  have hv := positive hb p k (t.biUnion site).card
  have hc := mul_nonneg (pow_pos (inv_pos.mpr hh) t.card).le hv.le
  unfold round
  refine (norm_smul_le ((extra b p D)⁻¹^t.card * Price.weight b p (4*k) (t.biUnion site).card)
    (gather M u s S P t site ht)).trans ?_
  rw [Real.norm_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (gather_bound M u s S P t site ht hD) hc).trans
    (extra_bound hb hp hd (card_pos.mpr ht) ?_)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_biUnion_le) (by positivity)

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
