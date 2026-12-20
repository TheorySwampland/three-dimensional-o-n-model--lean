module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Independent
import Mathlib.MeasureTheory.Integral.Pi

/-! Factor the free and fixed-angle integrals over disjoint regions,
os/vector/bridge.md, lines 52–59, and ising-ii/prism/joint.md, lines 79–97. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram

variable {I K : Type} [Fintype K] [Fintype I] [DecidableEq I]
  {D : K → Finset I} {F : K → (I → Circle) → ℝ}

theorem integral_independent_prod (hd : Pairwise (fun k l => Disjoint (D k) (D l)))
    (hc : ∀ k, Continuous (F k))
    (hu : ∀ k z w, (∀ i ∈ D k, z i = w i) → F k z = F k w) :
    (∫ z, ∏ k, F k z ∂XY.product I) = ∏ k, ∫ z, F k z ∂XY.product I := by
  classical
  suffices h : ∀ s : Finset K, (∫ z, ∏ k ∈ s, F k z ∂XY.product I) =
      ∏ k ∈ s, ∫ z, F k z ∂XY.product I from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hs : Disjoint (D k) (s.biUnion D) := by
      refine Finset.disjoint_left.mpr fun i hi his => ?_
      obtain ⟨l, hl, hil⟩ := Finset.mem_biUnion.mp his
      exact Finset.disjoint_left.mp (hd (show k ≠ l from fun h => hk (h ▸ hl))) hi hil
    have hp : Continuous (fun z => ∏ l ∈ s, F l z) :=
      continuous_finsetProd _ fun l _ => hc l
    simp only [Finset.prod_insert hk]
    rw [integral_independent hs (hc k) hp (hu k), ih]
    exact fun z w he => Finset.prod_congr rfl fun l hl => hu l z w fun i hi =>
      he i (Finset.mem_biUnion.mpr ⟨l, hl, hi⟩)

theorem pinned_independent_prod (hd : Pairwise (fun k l => Disjoint (D k) (D l)))
    (hc : ∀ k, Continuous (F k))
    (hu : ∀ k z w, (∀ i ∈ D k, z i = w i) → F k z = F k w)
    (T : Finset I) (a : I → Circle) :
    pinned T (fun z => ∏ k, F k z) a = ∏ k, pinned (T ∩ D k) (F k) a := by
  let G (k : K) (z : I → Circle) := F k (fixAngles T a z)
  have hG (k : K) : Continuous (G k) :=
    continuous_curry a ((hc k).comp (continuous_fixAngles T))
  have hg (k : K) (z w : I → Circle) (he : ∀ i ∈ D k, z i = w i) : G k z = G k w :=
    hu k _ _ fun i hi => by simp only [fixAngles, he i hi]
  refine (integral_independent_prod hd hG hg).trans (Finset.prod_congr rfl fun k _ => ?_)
  refine integral_congr_ae (ae_of_all _ fun z => hu k (fixAngles T a z)
    (fixAngles (T ∩ D k) a z) fun i hi => ?_)
  simp [fixAngles, hi]

theorem integral_coordinates (G : K → Circle → ℝ) (_hG : ∀ k, Continuous (G k)) :
    (∫ a, ∏ k, G k (a k) ∂XY.product K) = ∏ k, ∫ z, G k z ∂XY.uniform :=
  integral_fintype_prod_eq_prod (E := fun _ : K => Circle) G (μ := fun _ => XY.uniform)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
