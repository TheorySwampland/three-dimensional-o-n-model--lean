module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Exposure

/-! One distinguished occupation time and an odd number of separated times.
Keeping the distinguished site among the double labels permits a
common scale price, with opposite signs at the ordinary endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic

open Ratio
open Filter MeasureTheory NonGaussian Bridge Bridge.Sector Bridge.Arm Bridge.Occupation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Collision (State)
open Collision.Fusion.Estimate (H excess)
open Return (free_charge)
open Return.Visit
open Dipole.Label (Far)
open scoped Topology

variable {ρ : ℝ} (p : Degree ρ)
variable {β : ℝ} (hb : 0 ≤ β) {Λ S Y : Finset Site} {r l : ℕ} {L : ℝ}
local notation "G" => freeGraph hb Λ
local notation "ν" => freeState β

def Charges (μ : State) (x u v : Site) (Y : Finset Site) (r : ℕ) (L : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ r →
    Window.Balanced μ v u (insert x Y) (p.n+1) l (L * ((l : ℝ)^(-p.q))^p.n)

private theorem even_bound {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (a b : I) (w : List I) (hw : w.length = p.n+1) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ X Y : List I, w.Perm (X ++ Y) → X.length + Y.length = p.n+1 → X.length = Y.length →
      XY.fourier g.charge g.coupling ((labels X / labels Y)^2 * (evaluation b / evaluation a)) ≤ B) :
    (∫ s, (w.map fun i => time i s).prod ∂Occupation.law g a b) ≤ B := by
  refine (product_le g a b w).trans ((div_le_iff₀ (vacuum_pos _ _)).mpr ?_)
  rw [Occupation.moment, active, ContinuousMap.add_apply, zero_add]
  have hz : marked g w (Occupation.unit b + Occupation.unit a) 0 1 ≤ 0 := by
    refine marked_bound g w _ _ le_rfl fun X Y hp he => ?_
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_unit, Pi.zero_apply,
      Finset.sum_const_zero] at he
    have ht := hp.length_eq
    rw [hw, List.length_append] at ht
    obtain ⟨k,hk⟩ := p.odd
    omega
  refine add_le_of_nonpos_of_le hz ?_
  refine marked_bound g w _ _ (mul_nonneg hb (vacuum_pos g 1).le) fun X Y hp he => ?_
  rw [sum_unit, sum_unit] at he
  have ht := hp.length_eq
  rw [hw, List.length_append] at ht
  have hxy := h X Y hp (by omega) (by omega)
  change tagged g 1 _ _ ≤ _
  rw [tagged_eq, residual_one, Current.monomial_mul, Current.monomial_mul,
    charge_unit, charge_unit, charge_counts, charge_counts, mul_comm B]
  rw [div_pow, mul_comm (_ / _), div_mul_div_comm] at hxy
  exact mul_le_mul_of_nonneg_left hxy (vacuum_pos g 1).le

private theorem bound_at (a b d : ↥Λ)
    (hL : 0 ≤ L) (hc : Charges p ν d.val a.val b.val S r L)
    (hq : ∀ y ∈ S, (r:ℝ) ≤ dist d.val y) (hl : 1 ≤ l) (hr : l ≤ r)
    (t : Fin p.n → ↥Λ) (ht : ∀ i, (t i).val ∈ S)
    (hd : Pairwise fun i j => (l : ℝ) ≤ dist (t i).val (t j).val) :
    (∫ s, time d s * ∏ i, time (t i) s ∂Occupation.law G a b) ≤
      L * ((l : ℝ)^(-p.q))^p.n := by
  have hw (i) (hi : i ∈ List.ofFn (fun j => (t j).val)) : i ∈ S := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact ht j
  have hp : (List.ofFn (fun j => (t j).val)).Pairwise fun y z => (l : ℝ) ≤ dist y z :=
    List.pairwise_ofFn.mpr fun _ _ hij => hd hij.ne
  suffices (∫ s, ((d :: List.ofFn t).map fun i => time i s).prod ∂Occupation.law G a b) ≤
      L * ((l : ℝ)^(-p.q))^p.n by
    simpa only [List.map_cons, List.prod_cons, List.map_ofFn, List.prod_ofFn,
      Function.comp_apply] using this
  refine even_bound p G a b _ (by simp) (by positivity) fun X Y h hX hY => (free_charge hb _).trans ?_
  rw [map_mul, map_pow, map_div, relabel_labels, relabel_labels, map_div,
    relabel_evaluation, relabel_evaluation]
  have hv := h.map Subtype.val
  rw [List.map_cons, List.map_ofFn, List.map_append] at hv
  refine hc l hl hr _ _ ?_ ?_ ?_ ?_
  · rw [List.length_map,List.length_map]; exact hX
  · rw [List.length_map,List.length_map]; exact hY
  · intro z hz
    rcases List.mem_cons.mp (hv.mem_iff.mpr hz) with rfl|hz'
    · exact Finset.mem_insert_self ..
    exact Finset.mem_insert_of_mem (hw z hz')
  · apply hv.pairwise _ (fun h => Far.symm h)
    exact List.pairwise_cons.mpr ⟨fun z hz => (Nat.cast_le.mpr hr).trans (hq z (hw z hz)),hp⟩

private theorem weighted (a b d : ↥Λ)
    (j : Site → ↥Λ) (hj : ∀ y ∈ Y, (j y).val = y) (hL : 0 ≤ L)
    (hc : Charges p ν d.val a.val b.val Y r L) (hq : ∀ y ∈ Y, (r:ℝ) ≤ dist d.val y) :
    NearLeg.MarkedLaw (tilted hb a b d) (fun y => time (j y)) Y p.n r p.q
      (max L (H ν d.val a.val b.val)) := by
  refine ⟨fun _ _ => time_measurable _, fun _ _ => time_bound _, ?_, ?_⟩
  · intro y _
    refine le_trans (integral_mono_of_nonneg
      (Eventually.of_forall fun s => pow_nonneg (time_bound (j y) s).1 p.n)
      (integrable_const (1 : ℝ))
      (Eventually.of_forall fun s => pow_le_one₀ (time_bound (j y) s).1
        (time_bound (j y) s).2)) ?_
    rw [integral_const, smul_eq_mul, mul_one]
    exact (mass_le hb a b d).trans (le_max_right _ _)
  · intro l hl hr t ht hd
    have hm (i) : (j (t i)).val ∈ Y := by rw [hj _ (ht i)]; exact ht i
    have hs : Pairwise fun i k => (l : ℝ) ≤ dist (j (t i)).val (j (t k)).val := by
      intro i k hik
      rw [hj _ (ht i), hj _ (ht k)]
      exact hd hik
    rw [integral_tilted]
    exact (bound_at p hb a b d hL hc hq hl hr (j ∘ t) hm hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

include hb in
theorem expose (x u v : Site) (hL : 0 ≤ L) (hc : Charges p ν x u v Y r L)
    (hq : ∀ y ∈ Y, (r:ℝ) ≤ dist x y) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsFiniteMeasure μ)
      (w : Site → Ω → ℝ), μ.real Set.univ ≤ H ν x u v ∧
      (∀ y ∈ Y, excess ν x u v y ≤ (∫ s, w y s ∂μ) + ε) ∧
      NearLeg.MarkedLaw μ w Y p.n r p.q (max L (H ν x u v)) := by
  have he : ∀ᶠ Λ : Finset Site in atTop, ∀ y ∈ Y,
      excess ν x u v y ≤ finiteExcess hb Λ x u v y + ε := by
    refine (eventually_all_finset Y).mpr fun y _ => ?_
    filter_upwards [(tendsto_finiteExcess hb x u v y).eventually_const_lt
      (sub_lt_self _ hε)] with Λ h
    exact sub_le_iff_le_add.mp h.le
  obtain ⟨Λ, hΛ, hs, h⟩ := ((eventually_ge_atTop ({0,x,u,v} : Finset Site)).and
    ((eventually_ge_atTop Y).and he)).exists
  let a : ↥Λ := ⟨u, hΛ (by simp)⟩
  let b : ↥Λ := ⟨v, hΛ (by simp)⟩
  let d : ↥Λ := ⟨x, hΛ (by simp)⟩
  let j := retract (Λ := Λ) (show (0 : Site) ∈ Λ from hΛ (by simp))
  have hj (y : Site) (hy : y ∈ Y) : (j y).val = y := retract_val _ (hs hy)
  refine ⟨History ↥Λ, inferInstance, tilted hb a b d, inferInstance, fun y => time (j y),
    mass_le hb a b d, ?_, weighted p hb a b d j hj hL hc hq⟩
  intro y hy
  have ht := Return.Visit.lower hb a b d (j y)
  rw [hj y hy] at ht
  exact (h y hy).trans (add_le_add_left ht _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic
end
