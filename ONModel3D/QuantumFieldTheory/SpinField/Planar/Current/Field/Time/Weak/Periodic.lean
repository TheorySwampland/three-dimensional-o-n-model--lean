module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The true one-leg clock on a periodic graph with arbitrary exterior depletion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (response response_nonneg pairResponse pairResponse_nonneg)
open NonGaussian.Threshold (free_at_chi betaChi_pos)
open Scaling.Thermal.Length
open Twist.Row
open Twist.Row.Jump (tile mem_tile tile_card tile_size)
open scoped ENNReal

variable {t s : ℕ} {z : Site} {C K U ρ : ℝ}
open Filter
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian.Relative (block duration)
open Scaling.Thermal.Length.Weak (level level_pos level_sq ghost)
open NonGaussian.Bridge.Prediction (mem_region)

variable {L : ℕ} {P : Side} {o : Cube P} {q : Cube P → ℝ} {F e H : ℝ}

def unit (t : ℕ) := (t:ℝ)^3 * amplitude (XY.freeState betaChi) t
def density (t : ℕ) := level betaChi t ^ 2

theorem unit_pos (ht : 1 ≤ t) : 0 < unit t :=
  mul_pos (pow_pos (Nat.cast_pos.mpr ht) _) (amplitude_pos free_at_chi _)

theorem density_pos (ht : 1 ≤ t) : 0 < density t :=
  sq_pos_of_pos (level_pos ⟨betaChi_pos,le_rfl⟩ ht)

structure Ordinary (P : Side) (q : Cube P → ℝ) (o : Cube P) (z : Site) (t : ℕ)
    (e H : ℝ) : Prop where
  full : ∀ i ∈ tile t z, q (Region.place o i) = 1
  lower : ∀ i ∈ tile t z, ∀ j ∈ tile t z, e * density t ≤
    NonGaussian.Bridge.response (Region.graph P) q (Region.place o i) (Region.place o j)
  time : ∀ x : Cube P,
    (∑ i ∈ tile t z, ∑ j ∈ tile t z,
      pairResponse (Region.graph P) q x (Region.place o j) (Region.place o i)) ≤
      H * (t:ℝ)^3 * amplitude (XY.freeState betaChi) t *
        ∑ j ∈ tile t z, NonGaussian.Bridge.response (Region.graph P) q x (Region.place o j)

theorem intact {m : ℕ} (hp : 2*m < P.val) (hq : Fresh (ball m (Region.place o z)) q)
    (i : Site) (hi : i ∈ NonGaussian.Bridge.Prediction.region z m) :
    q (Region.place o i) = 1 := by
  apply hq.2.2
  have hh := Region.place_mem hp (Region.place o z) (mem_region.mp hi)
  rwa [← Region.place_add,sub_add_cancel] at hh

/-- The uniform argument uses the same translated chart for every
ordinary entrance point, including entrances outside the panel. -/
theorem ordinary (hρ : 0 ≤ ρ) (hr : ρ < 3) (hF : 1 ≤ F) :
    ∃ e H : ℝ, 0 < e ∧ 0 < H ∧ ∃ L : ℕ, 12 ≤ L ∧ ∀ t : ℕ, 1 ≤ t →
      NonGaussian.Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F t →
      ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*t) (Region.place o z)) q → Ordinary P q o z t e H := by
  obtain ⟨e,he,K,hK,L₁,hL₁,h⟩ := Label.Diagonal.uniform hρ hr hF
  obtain ⟨M,_,hi⟩ := Retain.Periodic.interior
  obtain ⟨C,hC,hc⟩ := block_price free_at_chi hρ hr
  let L := max L₁ (6*M)
  refine ⟨e,2*C*(1728*F)*(4*K),he,by positivity,L,hL₁.trans (le_max_left ..),?_⟩
  intro t ht hreg
  have hw : M*(3*(2*t)) ≤ L*t := by
    refine le_trans ?_ (Nat.mul_le_mul_right t (le_max_right L₁ (6*M)))
    exact le_of_eq (by ring)
  choose δ hδ hd using hc
  have hu := (eventually_all_finset (Finset.Iic (12*t))).mpr
    (fun v _ => hi M le_rfl (3*(2*t)) (hδ v))
  filter_upwards [(h K le_rfl L (le_max_left ..)).2 t ht hreg, hu,
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(L*t)))]
    with P hP hI hsize o z q hq
  have hD : (t:ℝ)^3 ≤ (tile t z).card := by rw [tile_card]; exact (tile_size ht).1
  have hl := hP o z q hq _ (Finset.Subset.refl _) hD
  obtain ⟨n,hn,hn',u,h₀,h₁⟩ := enclose ht z
  have hsub : block u n ⊆ NonGaussian.Bridge.Prediction.region z (3*(2*t)) :=
    fun i hi => mem_region.mpr (mem_tile.mp (h₁ hi))
  have hx := (hI n (Finset.mem_Iic.mpr ((Nat.lt_two_pow_self (n := n)).le.trans hn'))
    o z q hq.1 hq.2.1 (fun i hi => intact hsize hq i
      (NonGaussian.Bridge.Prediction.region_mono z hw hi))).restrict hsub
  refine ⟨fun i hi => hl.full i (hl.inside hi),
    fun i hi j hj => hl.lower i (hl.inside hi) j (hl.inside hj),fun x => ?_⟩
  have ht' := hd n hx hq.1 hq.2.1 (hl.injective.mono h₁) (fun i hi => hl.full i (h₁ hi)) x
  have he := external hl h₁ x
  have hk := zero_le_one.trans hK
  have htB := amplitude_pos free_at_chi t
  have htime := duration_le free_at_chi hρ hF ht hn hn' hreg
  have hp : 0 ≤ ∑ j ∈ block u n,
      NonGaussian.Bridge.response (Region.graph P) q x (Region.place o j) :=
    Finset.sum_nonneg fun _ _ => response_nonneg ..
  refine le_trans ?_ (ht'.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ 2*C)) he hp (by positivity)).trans_eq
      (by ring)))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h₀
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => pairResponse_nonneg _ hq.1 ..))
  exact Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum_of_subset_of_nonneg h₀ (fun _ _ _ => pairResponse_nonneg _ hq.1 ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
end
