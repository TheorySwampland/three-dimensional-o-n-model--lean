module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Cut.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation
import Mathlib.Tactic.Ring

/-! Removing a whole collar leaves an induced free graph. The next
collar is cut in that graph, with the same one-cut constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Finset StatisticalMechanics
open Recovery.Block.Compact.Cut (finite)
local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

private theorem continuous_product_origin :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℕ}, 1 ≤ t → ∀ n : ℕ, ∀ {V : Finset Site},
      (∀ i ∈ range n, collar 0 (scale t i) ⊆ V) →
      ∀ f : ℕ → Ω → ℝ,
        (∀ i ∈ range n, Continuous (f i)) →
        (∀ i ∈ range n, ∀ σ, 0 ≤ f i σ) →
        (∀ i ∈ range n, DependsOn (f i) (zone 0 (scale t i) : Set Site)) →
      (∫ σ, ∏ i ∈ range n, f i σ ∂(free V).toMeasure) ≤
        C^n * ∏ i ∈ range n, (∫ σ, f i σ ∂(free (collar 0 (scale t i))).toMeasure) := by
  obtain ⟨C,hC,hcut⟩ := finite Current.bounded_twist 24
  refine ⟨C,hC,fun {t} ht n => ?_⟩
  induction n with
  | zero =>
      intro V _ f _ _ _
      simp
  | succ n ih =>
      intro V hV f hc hp hd
      let D := collar 0 (scale t n)
      let B := (range n).biUnion fun i => zone 0 (scale t i)
      let G (σ : Ω) := ∏ i ∈ range n, f i σ
      let F (σ τ : Ω) := f n σ * G τ
      have hn : n ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_self n)
      have hVn : D ⊆ V := hV n hn
      have hVm : V.Nonempty :=
        (zone_nonempty 0 (scale t n)).mono ((zone_subset_collar 0 (scale t n)).trans hVn)
      have hi (i : ℕ) (h : i ∈ range n) : i ∈ range (n+1) := mem_range.mpr ((mem_range.mp h).trans (Nat.lt_succ_self _))
      have hSub (i : ℕ) (h : i ∈ range n) : collar 0 (scale t i) ⊆ V \ D := by
        intro x hx
        exact mem_sdiff.mpr ⟨hV i (hi i h) hx,
          fun hx' => Finset.disjoint_left.mp (collar_disjoint 0 ht (mem_range.mp h).ne) hx hx'⟩
      have hB : B ⊆ V := by
        intro x hx
        obtain ⟨j,hj,he⟩ := mem_biUnion.mp hx
        exact (hV j (hi j hj)) (zone_subset_collar _ _ he)
      have hGap (x : Site) (hx : x ∈ zone 0 (scale t n)) (y : Site) (hy : y ∈ B) :
          4*(scale t n : ℝ) ≤ ‖x-y‖ := by
        obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
        exact zone_gap 0 t (mem_range.mp hj).ne' hx hy
      have hG : Continuous G := continuous_finsetProd _ fun i hi' => hc i (hi i hi')
      have hF : Continuous F.uncurry := ((hc n hn).comp continuous_fst).mul (hG.comp continuous_snd)
      have hDependent : ∀ σ, DependsOn (F σ) (B : Set Site) := by
        intro σ τ ξ he
        apply congrArg (f n σ * ·)
        exact prod_congr rfl fun i hi' => hd i (hi i hi')
          (fun x hx => he x (mem_biUnion.mpr ⟨i,hi',hx⟩))
      have hOnce := hcut (scale_pos ht n) (zone_origin _) hGap hVm hVn hB F hF
        (fun σ τ => mul_nonneg (hp n hn σ) (prod_nonneg fun i hj => hp i (hi i hj) τ))
        (fun τ _ _ he => congrArg (· * G τ) (hd n hn he)) hDependent
      change (∫ σ, f n σ * G σ ∂(free V).toMeasure) ≤ C *
        ∫ σ, ∫ τ, f n σ * G τ ∂(free (V \ D)).toMeasure ∂(free D).toMeasure at hOnce
      simp_rw [integral_const_mul] at hOnce
      rw [integral_mul_const] at hOnce
      have hPrevious := ih hSub f (fun i h => hc i (hi i h)) (fun i h => hp i (hi i h))
        (fun i h => hd i (hi i h))
      have hk : 0 ≤ ∫ σ, f n σ ∂(free D).toMeasure := integral_nonneg (hp n hn)
      calc
        _ = ∫ σ, f n σ * G σ ∂(free V).toMeasure := by
          exact integral_congr_ae (.of_forall fun σ => by simp only [prod_range_succ,G,mul_comm])
        _ ≤ _ := hOnce
        _ ≤ (C * ∫ σ, f n σ ∂(free D).toMeasure) *
            (C^n * ∏ i ∈ range n, ∫ σ, f i σ ∂(free (collar 0 (scale t i))).toMeasure) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hPrevious (mul_nonneg (zero_le_one.trans hC) hk)
        _ = _ := by rw [pow_succ,prod_range_succ]; ring

private theorem move_back (o : Site) (V : Finset Site) : move o (move (-o) V) = V := by
  ext x
  obtain ⟨y,rfl⟩ : ∃ y : Site, x = o+y := ⟨x-o,by abel⟩
  rw [mem_move]
  simpa using (mem_move (-o) (o+y) (Λ := V))

private theorem free_translate (o : Site) (V : Finset Site) :
    translate o (free (move o V)) = free V := by
  unfold Recovery.Block.Compact.Cut.law
  rw [PhaseDiagram.XY.translate_free_volume]
  rfl

private theorem integral_recenter (o : Site) (V : Finset Site) {F : Ω → ℝ} (hF : Continuous F) :
    (∫ σ, F (shift (-o) σ) ∂(free (move (-o) V)).toMeasure) =
      ∫ σ, F σ ∂(free V).toMeasure := by
  have hm := free_translate o (move (-o) V)
  rw [move_back] at hm
  rw [← hm]
  change (∫ σ, (F ∘ shift (-o)) σ ∂(translate o (free V)).toMeasure) = _
  rw [integral_translate o (free V) (hF.comp (continuous_shift (-o)))]
  refine integral_congr_ae (.of_forall fun σ => congrArg F ?_)
  funext x
  simp [shift,← add_assoc]

/-- A common bound for cutting all collars in an arbitrary finite
free volume containing them. -/
theorem continuous_product :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℕ}, 1 ≤ t → ∀ (o : Site) (n : ℕ) {V : Finset Site},
      (∀ i ∈ range n, collar o (scale t i) ⊆ V) →
      ∀ f : ℕ → Ω → ℝ,
        (∀ i ∈ range n, Continuous (f i)) →
        (∀ i ∈ range n, ∀ σ, 0 ≤ f i σ) →
        (∀ i ∈ range n, DependsOn (f i) (zone o (scale t i) : Set Site)) →
      (∫ σ, ∏ i ∈ range n, f i σ ∂(free V).toMeasure) ≤
        C^n * ∏ i ∈ range n, (∫ σ, f i σ ∂(free (collar o (scale t i))).toMeasure) := by
  obtain ⟨C,hC,hOrigin⟩ := continuous_product_origin
  refine ⟨C,hC,fun {t} ht o n {V} hV f hc hp hd => ?_⟩
  let g (i : ℕ) (σ : Ω) := f i (shift (-o) σ)
  have hv (i : ℕ) (hi : i ∈ range n) : collar 0 (scale t i) ⊆ move (-o) V := by
    intro x hx
    have he := hV i hi ((collar_move o (scale t i)).symm ▸ (mem_move o x).2 hx)
    simpa using (mem_move (-o) (o+x)).2 he
  have hg (i : ℕ) (hi : i ∈ range n) : DependsOn (g i) (zone 0 (scale t i) : Set Site) := by
    intro σ τ he
    apply hd i hi
    intro x hx
    change σ (-o+x) = τ (-o+x)
    apply he
    have hh : o + (-o+x) ∈ move o (zone 0 (scale t i)) := by
      rw [← zone_move]
      simpa using hx
    exact (mem_move o (-o+x)).mp hh
  have h := hOrigin ht n hv g (fun i hi => (hc i hi).comp (continuous_shift (-o)))
    (fun i hi σ => hp i hi _) hg
  have hchange (i : ℕ) (hi : i ∈ range n) :
      (∫ σ, g i σ ∂(free (collar 0 (scale t i))).toMeasure) =
        ∫ σ, f i σ ∂(free (collar o (scale t i))).toMeasure := by
    have he : move (-o) (collar o (scale t i)) = collar 0 (scale t i) := by
      rw [collar_move]
      simpa using move_back (-o) (collar 0 (scale t i))
    rw [← he]
    exact integral_recenter o _ (hc i hi)
  have hProd := integral_recenter o V
    (F := fun σ => ∏ i ∈ range n, f i σ) (continuous_finsetProd _ hc)
  change (∫ σ, ∏ i ∈ range n, g i σ ∂(free (move (-o) V)).toMeasure) = _ at hProd
  rw [hProd] at h
  exact h.trans_eq (congrArg (C^n * ·) (prod_congr rfl hchange))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
