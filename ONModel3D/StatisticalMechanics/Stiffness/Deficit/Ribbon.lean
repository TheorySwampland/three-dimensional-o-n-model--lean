module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Window
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Rim

/-! The table of the time bonds of a column on a finite quotient of the lattice.
Its curvature in a homogeneous field converges to the curvature of the column
in the state of the field when the quotients become large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open Filter MeasureTheory PhaseDiagram LeeYang
open FixedCenter.Large (wedge contact curvature cost flow)
open FixedCenter.Large.Cylinder (Plate)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState fieldLaw)
open Slab (act fieldStiffness)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h : ℝ} {L n : ℕ} {T : Type} [AddCommGroup T] [Fintype T]
  {p : Site →+ T}


/-- The time bonds of the column in the quotient. -/
def ribbonBond (p : Site →+ T) (b : Fin n × Plate 0 L) : T × Fin 3 := (p (foot b), 0)

open scoped Classical in
/-- The set of time bonds of the column. -/
def ribbonSet (p : Site →+ T) (L n : ℕ) : Finset (T × Fin 3) :=
  Finset.univ.image (ribbonBond (L := L) (n := n) p)

open scoped Classical in
/-- The table with the value one on the time bonds of the column. -/
def ribbon (p : Site →+ T) (L n : ℕ) (f : T × Fin 3) : ℝ := if f ∈ ribbonSet p L n then 1 else 0

omit [Fintype T] in
theorem ribbonBond_injective (hp : Set.InjOn p (box (n + L + 1) : Set Site)) :
    Function.Injective (ribbonBond (L := L) (n := n) p) := fun _ _ h =>
  Sum.inr_injective ((isInside_split hp).inj (a₁ := .inr _) (a₂ := .inr _) h)

omit [Fintype T] in
theorem card_ribbonSet_le : ((ribbonSet p L n).card : ℝ) ≤ n * (2 * L + 1)^2 := by
  classical
  have h1 : (ribbonSet p L n).card ≤ n * (2 * L + 1)^2 := by
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      FixedCenter.Large.Cylinder.card_plate]
  exact_mod_cast h1

theorem sum_ribbon (hp : Set.InjOn p (box (n + L + 1) : Set Site)) (G : T × Fin 3 → ℝ) :
    ∑ f, ribbon p L n f * G f = ∑ b : Fin n × Plate 0 L, G (ribbonBond p b) := by
  classical
  simp only [ribbon, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  exact Finset.sum_image (ribbonBond_injective hp).injOn

theorem flow_ribbon (hp : Set.InjOn p (box (n + L + 1) : Set Site)) (η : T → Spin N) :
    flow Prod.fst (FixedCenter.Large.target p) (fun _ => β) i j (ribbon p L n) η =
      columnCurrent β i j L n (extendPeriod p η) := by
  refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) ((sum_ribbon hp
    fun f => β * wedge i j (η f.1) (η (FixedCenter.Large.target p f))).trans (Finset.sum_congr rfl fun b _ => ?_))
  · ring
  · simp only [ribbonBond, FixedCenter.Large.target, extendPeriod, map_add]

/-- The contact terms of the time bonds of the column. -/
def columnContact (β : ℝ) (i j : Fin N) (L n : ℕ) (σ : SpinConfiguration N) : ℝ :=
  ∑ b : Fin n × Plate 0 L, β * contact i j (σ (foot b)) (σ (foot b + Pi.single 0 1))

theorem cost_ribbon (hp : Set.InjOn p (box (n + L + 1) : Set Site)) (η : T → Spin N) :
    cost Prod.fst (FixedCenter.Large.target p) (fun _ => β) i j (ribbon p L n) η =
      columnContact β i j L n (extendPeriod p η) := by
  have hs (f : T × Fin 3) : ribbon p L n f ^ 2 = ribbon p L n f := by
    unfold ribbon
    split_ifs <;> norm_num
  refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) ((sum_ribbon hp
    fun f => β * contact i j (η f.1) (η (FixedCenter.Large.target p f))).trans (Finset.sum_congr rfl fun b _ => ?_))
  · rw [hs]
    ring
  · simp only [ribbonBond, FixedCenter.Large.target, extendPeriod, map_add]

theorem continuous_contact_pair (x y : Site) :
    Continuous fun σ : SpinConfiguration N => contact i j (σ x) (σ y) := by
  have hc (x : Site) (k : Fin N) : Continuous fun σ : SpinConfiguration N => (σ x).val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  exact ((hc _ _).mul (hc _ _)).add ((hc _ _).mul (hc _ _))

theorem continuous_columnContact : Continuous (columnContact (N := N) β i j L n) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_contact_pair _ _)

theorem curvature_ribbon (hp : Set.InjOn p (box (n + L + 1) : Set Site)) :
    curvature Prod.fst (FixedCenter.Large.target p) (fun _ => β) i j
        (act (N := N) i Prod.fst (FixedCenter.Large.target p) (fun _ => β) fun _ => h) (ribbon p L n) =
      (∫ σ, columnContact β i j L n σ ∂(fieldState β p i h).toMeasure) -
        ∫ σ, columnCurrent β i j L n σ ^ 2 ∂(fieldState β p i h).toMeasure := by
  rw [fieldState, integral_periodLaw _ _ continuous_columnContact,
    integral_periodLaw _ _ (F := fun σ => columnCurrent β i j L n σ ^ 2)
      (continuous_columnCurrent.pow 2), curvature, mean_act_eq, mean_act_eq]
  simp only [flow_ribbon hp, cost_ribbon hp]

theorem integral_columnContact (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) :
    (∫ σ, columnContact β i j L n σ ∂(fieldPhase β i h).toMeasure) =
      (n * (2 * L + 1)^2 : ℝ) * (β * fieldContact β i j h) := by
  have hc (x : Site) : (∫ σ, contact i j (σ x) (σ (x + Pi.single 0 1)) ∂(fieldPhase β i h).toMeasure) =
      fieldContact β i j h := by
    have h1 := Ward.integral_shift (isMirrored_fieldPhase (i := i) h2 hβ hh).stationary x
      (F := fun σ => contact i j (σ 0) (σ (Pi.single 0 1))) (continuous_contact_pair _ _)
    simpa only [add_zero, fieldContact] using h1
  unfold columnContact
  rw [integral_finsetSum _ fun b _ => (Twist.integrable (continuous_contact_pair _ _)).const_mul β]
  simp only [integral_const_mul, hc, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, FixedCenter.Large.Cylinder.card_plate, nsmul_eq_mul]
  push_cast
  ring

/-- The curvature of the column on large quotients is at least the stiffness in the field
times the volume, up to the square of the section. -/
theorem eventually_ribbon_ge (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (hij : i ≠ j)
    (hn : 0 < n) {Q : ℕ → Type} [∀ m, AddCommGroup (Q m)] [∀ m, Fintype (Q m)]
    {q : ∀ m, Site →+ Q m}
    (hq : ∀ S : Finset Site, ∀ᶠ m in atTop, Set.InjOn (q m) (S : Set Site)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, (n * (2 * L + 1)^2 : ℝ) * fieldStiffness β i j h -
      256 * Twist.IsPositive.decayConst * β * (2 * L + 1)^4 - ε ≤
        curvature Prod.fst (FixedCenter.Large.target (q m)) (fun _ => β) i j
          (act (N := N) i Prod.fst (FixedCenter.Large.target (q m)) (fun _ => β) fun _ => h) (ribbon (q m) L n) := by
  have h1 := (tendsto_field_integral (i := i) h2 hβ hh hq
    (continuous_columnContact (β := β) (i := i) (j := j) (L := L) (n := n))).sub
      (tendsto_field_integral (i := i) h2 hβ hh hq
        ((continuous_columnCurrent (β := β) (i := i) (j := j) (L := L) (n := n)).pow 2))
  rw [integral_columnContact h2 hβ hh] at h1
  have h3 := column_curvature_ge (L := L) h2 hβ hh hij hn
  filter_upwards [h1.eventually (lt_mem_nhds ((sub_lt_self _ hε).trans_le h3)),
    hq (box (n + L + 1))] with m hm hp
  rw [curvature_ribbon hp]
  exact hm.le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
