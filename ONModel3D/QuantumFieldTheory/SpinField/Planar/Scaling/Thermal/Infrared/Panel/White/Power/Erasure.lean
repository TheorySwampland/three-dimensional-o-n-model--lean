module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Erasure.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Debit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Deletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay the actual decrease in prediction benefit when the magnetic
answers inside the visited parent are erased. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Geometry (location)
open Stress.Fixed.Gap.Report (Test)
open White.Energy
local notation "Ω" => SpinConfiguration 2

private theorem sum_subtable_le {ι : Type} [DecidableEq ι] (H : Finset ι)
    (P : Finset ι → ℝ) (hP : ∀ S, 0 ≤ P S) :
    (∑ S ∈ (univ : Finset (Finset H)).erase ∅,
        P (S.map ⟨Subtype.val, Subtype.val_injective⟩)) ≤
      ∑ S ∈ H.powerset.erase ∅, P S := by
  let e : H ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let g := (mapEmbedding e).toEmbedding
  have hsub : ((univ : Finset (Finset H)).erase ∅).map g ⊆ H.powerset.erase ∅ := by
    intro T hT
    obtain ⟨S,hS,rfl⟩ := mem_map.mp hT
    change S.map e ∈ H.powerset.erase ∅
    refine mem_erase.mpr ⟨?_, mem_powerset.mpr ?_⟩
    · intro he
      exact (mem_erase.mp hS).1 (map_eq_empty.mp he)
    · intro p hp
      obtain ⟨q,_,rfl⟩ := mem_map.mp hp
      exact q.property
  change (∑ S ∈ (univ : Finset (Finset H)).erase ∅, P (g S)) ≤ _
  rw [← sum_map (e := g) (f := P)]
  exact sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hP S

theorem erasure_price (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {b : Length.Band} {R : ℕ} {N : ℝ} (t : Grid (XY.freeState b) R N),
      (R:ℝ)*m b ≤ 1 → t.Bounded →
      ∀ {U : Finset Site} (ω : t.Ω U) (i : ℕ) (z : t.Stops U) (a : ↥(t.B U)),
      i < t.f → a ∈ t.active ω i z →
      ∀ (J : Finset (Site × ℕ)) (L F : Finset Site) (f : Ω → ℝ),
      Test f 1 → DependsOn f (F : Set Site) →
      Disjoint F (t.parent (location t.r ω a) i) → Disjoint L (t.parent (location t.r ω a) i) →
      (∀ p ∈ J, ∀ j, DependsOn (fun σ => t.θ * t.pilot p σ j)
        (↑(t.parent (location t.r ω a) i) : Set Site)ᶜ) →
      let H := Record.inside t (location t.r ω a) i (t.prior ω z i)
      Disjoint J H → Record.Separated t H →
      (∀ p ∈ H, p.1 ∉ t.child (location t.r ω a) i) →
      t.benefitAt f (L ∪ t.child (location t.r ω a) i) (J ∪ H) ≤
        t.benefitAt f (L ∪ t.child (location t.r ω a) i) J + t.debit K ω i a z := by
  obtain ⟨K,hK,hSignal⟩ := erasure_predict ht
  refine ⟨K,hK,?_⟩
  intro b R N t hR hb U ω i z a hi ha J L F f hf hfF hF hL ho
  let P := t.parent (location t.r ω a) i
  let A := t.child (location t.r ω a) i
  let W := F ∪ (L ∪ A)
  let H := Record.inside t (location t.r ω a) i (t.prior ω z i)
  change Disjoint J H → Record.Separated t H → (∀ p ∈ H, p.1 ∉ A) → _
  intro hd hsep hchild
  have hW : ∀ x ∈ W, x ∈ A ∨ x ∉ P := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact .inr (disjoint_left.mp hF hx)
    · rcases mem_union.mp hx with hx | hx
      · exact .inr (disjoint_left.mp hL hx)
      · exact .inl hx
  have hpast (p) (hp : p ∈ H) : p ∈ t.prior ω z i := ((Record.mem_inside t).mp hp).1
  have hinside (p) (hp : p ∈ H) : p.1 ∈ P := ((Record.mem_inside t).mp hp).2
  have hAge (p) (hp : p ∈ H) : p.2 < i := (t.prior_origin ω (hpast p hp)).1
  have hSelected (p) (hp : p ∈ H) : ∃ q ∈ t.selected ω, location t.r ω q = p.1 := by
    obtain ⟨q,hq,he,_⟩ := (t.prior_origin ω (hpast p hp)).2
    exact ⟨q,hq,he.symm⟩
  let μ := (XY.freeState b).toMeasure
  let ρ := Answer.tableWeight μ (fun p : J => t.pilot p) t.θ
  let B (S : Finset H) : ℝ := ∏ p ∈ S,
    t.θ * (K * leg (XY.freeState b) (t.erasureRadius i S p) / leg (XY.freeState b) (t.length p.val.2))
  let cost (S : Finset (Site × ℕ)) : ℝ := ∏ p ∈ S, t.debitFactor K i S p
  have hPrice : 9 * (∑ S ∈ (univ : Finset (Finset H)).erase ∅, B S^2) ≤ t.debit K ω i a z := by
    rw [t.debit_active K ω ha]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (sum_le_sum fun S _ => ?_).trans
      (sum_subtable_le H cost fun S => prod_nonneg fun p _ => t.debitFactor_nonneg K i S p)
    let e : H ↪ Site × ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    let V := S.map e
    have hV : V ⊆ H := by
      intro p hp
      obtain ⟨q,_,rfl⟩ := mem_map.mp hp
      exact q.property
    obtain ⟨hSize,_⟩ := t.fresh_boxes ω hi hV hsep hAge hSelected hinside hchild hW
    change B S ^ 2 ≤ cost V
    rw [show cost V = ∏ p ∈ V, t.debitFactor K i V p from rfl,
      show B S = ∏ p ∈ S, t.θ * (K * leg (XY.freeState b) (t.erasureRadius i S p) /
        leg (XY.freeState b) (t.length p.val.2)) from rfl, ← prod_pow]
    rw [show V = S.map e from rfl, prod_map]
    refine prod_le_prod₀ (fun p _ => sq_nonneg _) fun p hp => ?_
    have hpV := mem_map_of_mem e hp
    have hrad := (hSize p hpV).1
    have hp0 : 1 ≤ t.freshRadius i V p := by have := t.length_pos p.val.2; omega
    exact t.fresh_le_debitFactor ω (Nat.zero_le _ |>.trans_lt (hAge p p.property))
      hi hpV (hAge p p.property) hp0 (fun q hq => hSelected q (hV hq)) K
  have hStable (y : J → Answer.Bit) (D : Finset Site) (hD : D ⊆ P) : Stable b D (ρ y) := by
    have hu : Stable b D μ := stable
      (inRegion_of_gibbs (XY.freeState_gibbs b) D D Subset.rfl)
    exact hu.table (fun (p : J) => hb p)
      (fun p j => (ho p p.property j).mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hD))) y
  have hBranch (y : J → Answer.Bit) :
      Answer.tableBenefit (ρ y) (L ∪ A) f (fun p : H => t.pilot p) t.θ -
        benefit (ρ y) (L ∪ A) f ≤ (ρ y).real Set.univ * t.debit K ω i a z := by
    have hTest : DependsOn f (W : Set Site) := hfF.mono (Finset.coe_subset.mpr subset_union_left)
    have h := Deletion.of_predict (L := L ∪ A) (W := W) (B := B) hf hTest subset_union_right
      (fun (p : H) => hb p) (fun axis S _ =>
        hSignal t hR hb ω i z a hi H W hpast hinside hsep hchild hW (ρ y) (hStable y) axis S)
    refine h.trans ?_
    rw [mul_comm (9:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hPrice measureReal_nonneg
  have hprob : (∑ y : J → Answer.Bit, (ρ y).real Set.univ) = 1 := by
    calc
      _ = ((∑ y : J → Answer.Bit, ρ y) Set.univ).toReal := by
        rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
          ENNReal.toReal_sum (fun y _ => measure_ne_top (ρ y) Set.univ)]
        rfl
      _ = 1 := by
        change ((∑ y : J → Answer.Bit, Answer.tableWeight μ (fun p : J => t.pilot p) t.θ y)
          Set.univ).toReal = 1
        rw [Answer.sum_tableWeight μ (fun (p : J) => hb p)]
        exact probReal_univ
  have hsub : t.benefitAt f (L ∪ A) (J ∪ H) - t.benefitAt f (L ∪ A) J ≤ t.debit K ω i a z := by
    unfold benefitAt
    rw [Answer.tableBenefit_union_sub μ (L ∪ A) f hd hb]
    refine (sum_le_sum fun y _ => hBranch y).trans_eq ?_
    rw [← sum_mul, hprob, one_mul]
  linarith only [hsub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
