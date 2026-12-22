module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Parameters
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Protection
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Moment

/-! A positive cost at the actual first entrance of each short interval. Earlier weights remain on the original word, and only the new wave is integrated at this step. -/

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
open Experiment
variable {k₀ k J : ℕ} {d c C Z r : ℝ} {l u v : List Segment}

theorem entrance (hν : IsFreeBoundaryState betaChi ν)
    (hM : 9 ≤ M) (hc : 0 < c) (hC : 0 < C) (hZ : 0 < Z)
    (hm : Moments ν ρ d c C M s.v) (he : Exchange ν ρ Z j) (hj : j ≤ s.v)
    (hL : Admissible (dyadicLog (boxSum ν)) η k₀ k J N (u ++ s::v))
    (hk : 0 < k) (hK : 0 ≤ K) (hA : 0 ≤ A) (hr : 1/2 ≤ r)
    (hδ : 0 ≤ δ) (hs : δ + 1/(k₀:ℝ)^2 ≤ 1/1000000)
    (hready : Ready K A d c Z k₀) (hshort : s.long = false)
    (hi : Intact q x (M*2^s.v)) (ht : points T = block (corner s.v x) s.v)
    (ω : Table) (a : ↥Λ) :
    row G q a T (chance Subtype.val K A δ r k₀ k (u ++ s::v) s ω) ≤
      ENNReal.ofReal ((2:ℝ)^(-Trial.cost c C)) * row G q a T 1 := by
  have hk₀ : 0 < k₀ := lt_of_lt_of_le (by decide) hready.large
  have hlen : s.u + k₀ = s.v := by
    have hv := hL.valid s (by simp)
    rw [Segment.Valid,hshort] at hv
    exact hv.1
  obtain ⟨hb,hh⟩ := hready.box hlen
  obtain ⟨e,hh'⟩ := choose_forward hL hk₀ hk hδ hs hh ω id x
  have hprotect (i : ↥Λ) (ht' : tile s.v i.val = tile s.v x) (t : Wave.Coeff)
      (y : ↥Λ) (hz : ahead e s.v x y.val) :
      ¬good Subtype.val A δ k₀ k (u ++ s::v) s ω i t y := hh' i.val ht' t y.val hz
  obtain ⟨hy,h₁,h₂,htotal⟩ := hm hi ht e a
  have hT := Finset.card_pos.mp (show 0 < T.card by rw [cell_card ht]; positivity)
  refine loss hL hk₀ hk hδ (hs.trans (by norm_num)) hshort hA hK hb
    (fun _ hi' => same_tile ht hi') hT hi.nonneg hi.upper (Relative.duration_pos hν ρ s.v)
    (portion_pos hZ k₀).le hc hC (hready.half hlen hr) hy ?_ ?_ h₁ h₂
    (hready.small hK hA hZ (Finset.sum_nonneg fun _ _ => response_nonneg ..) htotal)
  · exact fun i h' t y hz => hprotect i (same_tile ht h') t y (front_ahead (marked hz))
  · intro i hi' t w _ p hp hp' hf
    exact he (e := e) hM hi ht hlen hj hp hp'
      (fun z hz => hf z (.inr (hprotect i (same_tile ht hi') t z hz))) i w

theorem step (hν : IsFreeBoundaryState betaChi ν)
    (hM : 9 ≤ M) (hc : 0 < c) (hC : 0 < C) (hZ : 0 < Z)
    (hm : Moments ν ρ d c C M s.v) (he : Exchange ν ρ Z j) (hj : j ≤ s.v)
    (hL : Admissible (dyadicLog (boxSum ν)) η k₀ k J N (u ++ s::v))
    (hk : 0 < k) (hK : M + 1 ≤ K) (hA : 0 ≤ A) (hr : 1/2 ≤ r)
    (hδ : 0 ≤ δ) (hs : δ + 1/(k₀:ℝ)^2 ≤ 1/1000000)
    (hready : Ready K A d c Z k₀) (hshort : s.long = false)
    (hΩ : Room Λ L N M) (hD : K+2 ≤ D) (ha : a.val = -pole D (2^N)) :
    let H := events (fun i : ↥Λ => i.val) K A δ k₀ k (u ++ s::v)
    total law (ends Λ L (2^N)) (ordinary G 1 a) (weight r (u ++ [s]) H) ≤
      ENNReal.ofReal ((2:ℝ)^(-Trial.cost c C)) *
        total law (ends Λ L (2^N)) (ordinary G 1 a) (weight r u H) := by
  have hb := hL.bounded s (by simp)
  have h8 : 8 ≤ K := by
    have : (9:ℝ) ≤ M := by exact_mod_cast hM
    linarith only [this,hK]
  have hk₀ : 0 < k₀ := lt_of_lt_of_le (by decide) hready.large
  refine stage hL hk₀ hk (le_trans (by norm_num) hr) h8
    (fun _ hz => pole_outside (by linarith only [h8]) hD ha hz hb)
    ENNReal.ofReal_ne_top ?_
  intro ω z hz w p hp
  have hi := hΩ.intact hz hb hK hp
  have hsub := hi.mono (Nat.le_mul_of_pos_left (2^s.v) (show 0 < M by omega))
  exact entrance hν hM hc hC hZ hm he hj hL hk (by linarith only [h8]) hA hr hδ hs
    hready hshort hi (cell_points hz hb hsub.inside) ω w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
