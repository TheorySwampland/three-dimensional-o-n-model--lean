module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Block
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Result

/-! First time estimate for the true forward translate. The averaged probe bound works for any two disjoint halves of the parent block, without additional separation conditions between those halves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short

open Filter MeasureTheory Budget Bridge Threshold Crossing
open Bridge.Prediction (region mem_region region_mono observedSites mem_observedSites)
open Relative (points block block_dist)
open Relative.Probe (points_in points_card lifted_points frame frame_inside frame_outside)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ : Finset Site} {s : Segment} {x y z : Site} {n i j N L D : ℕ}
    {a b w : ↥Λ} {q : ↥Λ → ℝ} {T Y : Finset ↥Λ}
    {K A η δ ρ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open Height.Local
variable {e : Axis} {B M : ℕ}
open Relative (duration duration_pos)
open NearLeg (factor factor_pos)
variable {c d : ℝ}

theorem halves (h : T.card = (2^i)^3) (hi : 1 ≤ i) :
    ∃ U V : Finset ↥Λ, U ⊆ T ∧ V ⊆ T ∧ Disjoint U V ∧
      (↑(2^i:ℕ):ℝ)^3/4 ≤ U.card ∧ (↑(2^i:ℕ):ℝ)^3/4 ≤ V.card := by
  obtain ⟨U,hu,he⟩ := Finset.exists_subset_card_eq (Nat.div_le_self T.card 2)
  have ht : 2 ≤ T.card := by
    rw [h]
    exact (Nat.pow_one (2:ℕ)).symm.le.trans ((Nat.pow_le_pow_right (by decide) hi).trans
      (Nat.le_self_pow (by decide) _))
  refine ⟨U,T \ U,hu,Finset.sdiff_subset,Finset.disjoint_sdiff,?_⟩
  rw [Finset.card_sdiff_of_subset hu,he,div_le_iff₀ (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  exact_mod_cast (show (2^i)^3 ≤ (T.card/2)*4 ∧ (2^i)^3 ≤ (T.card-T.card/2)*4 by omega)

theorem probes (hM : 8 ≤ M)
    (hL : L ≤ M) (h : Intact q x (M*2^i)) (ht : points T = block (corner i x) i)
    (hi : 1 ≤ i) (hl : Relative.Probe.Lower ν ρ i L c) (e : Axis) :
    ∃ U V : Finset ↥Λ, U ⊆ T ∧ V ⊆ T ∧ Disjoint U V ∧
      c * ((↑(2^i:ℕ):ℝ)^3)^2 * boxDensity ν (2^i) * duration ν ρ i ≤
        ∑ y ∈ marks Λ e i x, ∑ a ∈ U, ∑ b ∈ V, pairResponse G q a b y := by
  have hv := (h.mono (Nat.mul_le_mul_right (2^i) hM)).inside
  have hh := h.mono (Nat.mul_le_mul_right (2^i) hL)
  obtain ⟨U,V,hu,hv',hd,hU,hV⟩ := halves (cell_card ht) hi
  have hs : points T ⊆ region x (8*2^i) := ht ▸ parent_sub i x
  have hsub {P : Finset ↥Λ} (hp : P ⊆ T) : points P ⊆ region x (8*2^i) :=
    (Finset.image_mono Subtype.val hp).trans hs
  have hc {P : Finset ↥Λ} (hp : P ⊆ T) := (Finset.card_le_card hp).trans_eq (cell_card ht)
  refine ⟨U,V,hu,hv',hd,?_⟩
  rw [show c * ((↑(2^i:ℕ):ℝ)^3)^2 * boxDensity ν (2^i) =
    c * (↑(2^i:ℕ):ℝ)^3 * boxSum ν (2^i) by unfold boxDensity; field_simp]
  exact hl hh.inside h.nonneg hh.clean (hsub hu) (hsub hv')
    ((marks_eq hv).le.trans (front_sub ..))
    (fun _ hy _ ha => front_near (marked hy) (same_tile ht (hu ha)))
    (fun _ hy _ hb => front_near (marked hy) (same_tile ht (hv' hb)))
    (hc hu) (hc hv') (marks_card hv) hU hV

theorem first (hν : IsFreeBoundaryState betaChi ν) (hM : 8 ≤ M)
    (hL : L ≤ M) (h : Intact q x (M*2^i)) (ht : points T = block (corner i x) i)
    (hi : 1 ≤ i) (hl : Relative.Probe.Lower ν ρ i L c)
    (hd : 0 < d) (hr : LowerRow d q i x) (e : Axis) (a : ↥Λ) :
    d * c / (2*factor) * (∑ b ∈ T, response G q a b) ≤
      Trial.markMass G q a T (marks Λ e i x) / duration ν ρ i := by
  obtain ⟨U,V,hU,hV,hdis,hp⟩ := probes hM hL h ht hi hl e
  have hm : points T ⊆ frame x i := ht.le.trans ((parent_sub i x).trans (frame_inside _ _))
  rw [le_div_iff₀ (duration_pos hν _ _),mul_right_comm]
  refine Trial.first_of_probe h.nonneg hU hV hdis (by positivity) (boxDensity_pos hν
    (by positivity)) factor_pos hd.le (by exact_mod_cast (cell_card ht).le)
    (fun y hy => hr.small hd hm a y (frame_inside _ _ (front_sub _ _ _ (marked hy)))) ?_ hp
  intro y hy b hb
  refine (response_le_twoPoint hν h.upper b y).trans (NearLeg.point_near hν (by positivity) ?_)
  have hs := (front_separation (marked hy) (same_tile ht hb)).1
  rw [dist_eq_norm,norm_sub_rev] at hs
  rw [Nat.cast_pow,Nat.cast_two]
  linarith only [hs,norm_nonneg (y.val-b.val)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
