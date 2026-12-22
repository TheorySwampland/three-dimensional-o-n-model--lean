module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Step
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Mass

/-! Uniform loss on each selected short interval of the common height experiment. The cost and the intact radius are chosen before the short length, independently of all long-interval parameters. -/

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
open Critical (Spacing)
variable {F : Spacing → SpinConfiguration 2 → Field 2}

theorem at_index (hν : IsFreeBoundaryState betaChi ν)
    (hM : 9 ≤ M) (hc : 0 < c) (hC : 0 < C) (hZ : 0 < Z)
    (hL : Admissible (dyadicLog (boxSum ν)) η k₀ k J N l)
    (hk : 0 < k) (hK : M + 1 ≤ K) (hA : 0 ≤ A) (hr : 1/2 ≤ r)
    (hδ : 0 ≤ δ) (hs : δ + 1/(k₀:ℝ)^2 ≤ 1/1000000)
    (hready : Ready K A d c Z k₀)
    (hΩ : Room Λ L N M) (hD : K+2 ≤ D) (ha : a.val = -pole D (2^N))
    (hi : i < l.length) (hshort : l[i].long = false)
    (hm : Moments ν ρ d c C M l[i].v) (he : Exchange ν ρ Z j) (hj : j ≤ l[i].v) :
    let H := retained law a L (2^N) r K A δ k₀ k l
    H (i+1) ≤ ENNReal.ofReal ((2:ℝ)^(-(min (Trial.cost c C) 1))) * H i := by
  have ht : l.take i ++ l[i] :: l.drop (i+1) = l := by
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have hh := step hν hM hc hC hZ hm he hj (u := l.take i) (v := l.drop (i+1))
    (by rw [ht]; exact hL) hk hK hA hr hδ hs hready hshort hΩ hD ha
  dsimp only at hh
  rw [ht,List.take_append_getElem hi] at hh
  exact hh.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (min_le_left _ _)))) _)

def Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (M V k₀ : ℕ) (c K A : ℝ) : Prop :=
  ∀ {Λ : Finset Site} {N L D k J : ℕ} {η δ r : ℝ} {l : List Segment} {a : ↥Λ},
    Admissible (dyadicLog (boxSum ν)) η k₀ k J N l →
    0 < k → 1/2 ≤ r → 0 ≤ δ → δ + 1/(k₀:ℝ)^2 ≤ 1/1000000 →
    Room Λ L N M → K+2 ≤ D → a.val = -pole D (2^N) →
    let H := retained law a L (2^N) r K A δ k₀ k l
    ∀ (i : ℕ) (hi : i < l.length), V ≤ l[i].v → l[i].long = false →
      H (i+1) ≤ ENNReal.ofReal ((2:ℝ)^(-c)) * H i

theorem uniform (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F) :
    ∃ (M V : ℕ) (c : ℝ), 9 ≤ M ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ K A : ℝ, M + 1 ≤ K → 0 ≤ A →
        ∀ᶠ k₀ : ℕ in atTop, Bound ν M V k₀ c K A := by
  let p : ℝ := 23/8
  have hp : 11/4 < p := by norm_num [p]
  have hp' : p < 3 := by norm_num [p]
  obtain ⟨R,b,t,U,hR,_,ht,hU,ht',hh⟩ := moments hν hF hW hp hp'
  obtain ⟨j,Z,hZ,he⟩ := exchange hν (by norm_num [p] : 0 ≤ p) hp'
  obtain ⟨n,hn⟩ := eventually_atTop.1 hh
  refine ⟨R,max n j,min (Trial.cost t U) 1,hR,
    lt_min (Trial.cost_spec ht hU ht').1 zero_lt_one,min_le_right ..,?_⟩
  intro kA a₀ hkA ha₀
  filter_upwards [ready kA a₀ Z b ht] with n₀ hready
  intro Ω m l₀ D k J η δ r l a hL hk hr hδ hsm hΩ hD ha H u hu hv hshort
  have hv' := hL.valid _ (List.getElem_mem hu)
  rw [Segment.Valid,hshort] at hv'
  exact at_index hν hR ht hU hZ hL hk hkA ha₀ hr hδ hsm hready hΩ hD ha hu hshort
    (hn _ (le_trans (le_max_left _ _) hv) hv'.2) he (le_trans (le_max_right _ _) hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
