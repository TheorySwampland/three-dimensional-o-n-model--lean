module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Pair

/-! Uniform windows on finite sets and the far annuli of twoplane/average.md (1). The
annulus becomes wider when the near distance decreases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open MeasureTheory
open Growth hiding Exchange
open Duration (Window windowed unit two windowed_unit)
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {ρ : ℝ}

/-- The window with the value `a` on `T`. -/
def uniform (T : Finset Site) (a : ℝ) : Window := Finsupp.indicator T fun _ _ => a

theorem uniform_nonneg {T : Finset Site} {a : ℝ} (ha : 0 ≤ a) : 0 ≤ uniform T a := by
  intro x
  rw [uniform,Finsupp.indicator_apply]
  split_ifs
  exacts [ha,le_rfl]

theorem uniform_ne_zero {T : Finset Site} {a : ℝ} (ha : a ≠ 0) (hT : T.Nonempty) :
    uniform T a ≠ 0 := by
  obtain ⟨x,hx⟩ := hT
  refine Finsupp.ne_iff.mpr ⟨x,?_⟩
  rw [uniform,Finsupp.indicator_apply,dite_eq_left hx]
  exact ha

/-- A negative uniform window is an average over its sites. -/
theorem windowed_uniform (P M : Multiset Window) (T : Finset Site) (a : ℝ) :
    windowed i j ν P (uniform T a ::ₘ M) = ∑ t ∈ T, a * windowed i j ν P (unit t ::ₘ M) := by
  rw [windowed_negative,uniform,Finsupp.sum_indicator_index]
  exact fun _ _ => zero_mul _

theorem two_uniform (p : Profile i j ν) (z : Site) (T : Finset Site) (a : ℝ) :
    two i j ν (unit z) (uniform T a) = ∑ t ∈ T, a * charge i j 1 ν (t - z) := by
  refine (windowed_uniform {unit z} 0 T a).trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [← two_unit p]; rfl

theorem triple_uniform (x z : Site) (T : Finset Site) (a : ℝ) :
    windowed i j ν {unit x,unit x} {unit z,uniform T a} = ∑ t ∈ T, a * triple i j ν x z t := by
  rw [Multiset.pair_comm (unit z)]
  refine (windowed_uniform _ {unit z} T a).trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [triple_comm,← triple_unit]; rfl

/-- The sites `v` with `D / 2 + s ≤ |v| ≤ 3 D - s`. -/
def annulus (D s : ℕ) : Finset Site :=
  {v ∈ box (3 * D) | D + 2 * s ≤ 2 * radius v ∧ radius v + s ≤ 3 * D}

theorem mem_annulus {D s : ℕ} {v : Site} :
    v ∈ annulus D s ↔ D + 2 * s ≤ 2 * radius v ∧ radius v + s ≤ 3 * D := by
  rw [annulus,Finset.mem_filter,← radius_le]
  exact ⟨fun h => h.2,fun h => ⟨by omega,h⟩⟩

theorem card_annulus {D : ℕ} (hD : 1 ≤ D) (s : ℕ) : ((annulus D s).card : ℝ) ≤ 343 * (D:ℝ) ^ 3 := by
  have h : (annulus D s).card ≤ (7 * D) ^ 3 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Pressure.box_card]
    exact Nat.pow_le_pow_left (by omega) 3
  calc ((annulus D s).card : ℝ) ≤ ((7 * D) ^ 3 : ℕ) := by exact_mod_cast h
    _ = 343 * (D:ℝ) ^ 3 := by push_cast; ring

theorem annulus_nonempty {D s : ℕ} (h : 2 * s ≤ D) : (annulus D s).Nonempty :=
  ⟨axis D,mem_annulus.mpr (by rw [radius_axis]; omega)⟩

/-- A translation of the annulus by a short vector lies in a wider annulus. -/
theorem annulus_shift {D s t : ℕ} {v x : Site} (hv : v ∈ annulus D s) (h : radius x + t ≤ s) :
    v - x ∈ annulus D t := by
  rw [mem_annulus] at hv ⊢
  have h₁ := radius_triangle v x 0
  have h₂ := radius_triangle (v - x) 0 x
  rw [sub_zero,sub_zero] at h₁
  rw [sub_zero,zero_sub,radius_neg] at h₂
  have h₃ : radius (v - x) ≤ radius v + radius x := by
    have := radius_add v (-x)
    rwa [radius_neg,← sub_eq_add_neg] at this
  omega

/-- The average over the far end for the near distance `t`, average.md (1). -/
def Far (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (ρ Z : ℝ) (t : ℕ) : Prop :=
  ∀ u : Site, radius u = t → ∀ D : ℕ, 32 * t ≤ D →
    ∑ v ∈ annulus D t, triple i j ν 0 u v ≤
      Z * ((D:ℝ) ^ 3 * axial i j ν (D / 4) * envelope i j ν ρ t)

/-- The far average seen from another site. -/
theorem Far.shift (h : BoundaryState β ν) (p : Profile i j ν) {Z : ℝ} {x z : Site} {t s D : ℕ}
    (hf : Far i j ν ρ Z t) (hz : radius (z - x) = t) (hD : 32 * t ≤ D) (hx : radius x + t ≤ s) :
    ∑ v ∈ annulus D s, triple i j ν x z v ≤
      Z * ((D:ℝ) ^ 3 * axial i j ν (D / 4) * envelope i j ν ρ t) := by
  refine le_trans ?_ (hf (z - x) hz D hD)
  calc ∑ v ∈ annulus D s, triple i j ν x z v
      = ∑ v ∈ annulus D s, triple i j ν 0 (z - x) (v - x) :=
        Finset.sum_congr rfl fun v _ => triple_translate h.stationary x z v
    _ = ∑ v ∈ (annulus D s).image (fun v => v - x), triple i j ν 0 (z - x) v :=
        (Finset.sum_image fun _ _ _ _ h => sub_left_injective h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun v hv =>
        annulus_shift hv hx) fun v _ _ => p.triple_nonneg _ _ _

/-- The lists of double labels and two negative windows as a table of the recursion. -/
theorem doubledWindow_list {X Y : List Site} (φ : Bool → Window) :
    doubledWindow (Sum.elim X.get Y.get) φ (Finset.univ.map .inl) ∅ =
        ((X ++ X : List Site) : Multiset Site).map unit ∧
      doubledWindow (Sum.elim X.get Y.get) φ (Finset.univ.map .inr) Finset.univ =
        φ true ::ₘ φ false ::ₘ ((Y ++ Y : List Site) : Multiset Site).map unit := by
  have hX : (Finset.univ : Finset (Fin X.length)).val.map X.get = (X : Multiset Site) := by
    rw [Fin.univ_val_map,List.ofFn_get]
  have hY : (Finset.univ : Finset (Fin Y.length)).val.map Y.get = (Y : Multiset Site) := by
    rw [Fin.univ_val_map,List.ofFn_get]
  constructor
  · simp only [doubledWindow,Finset.map_val,Multiset.map_map,Finset.empty_val,Multiset.map_zero,
      add_zero,← Multiset.coe_add,Multiset.map_add]
    rw [← hX,Multiset.map_map]; rfl
  · have hb : (Finset.univ : Finset Bool).val.map φ = φ true ::ₘ φ false ::ₘ 0 := rfl
    simp only [doubledWindow,Finset.map_val,Multiset.map_map,← Multiset.coe_add,Multiset.map_add,hb]
    rw [← hY,Multiset.map_map,add_comm]
    simp only [Multiset.cons_add,zero_add]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
