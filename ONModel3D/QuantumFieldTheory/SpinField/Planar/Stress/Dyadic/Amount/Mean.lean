module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Mean

/-!
# Average variation of each selected tuple

The complete color is exactly the independent layer being refreshed.
The budget is used separately for each tuple. No bound conditional on
all realized heights is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

open Height.Distance

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {ω : Sample}
    {k u : Label} {inner : Bool} {E : ℝ}
    {S T : Finset Label} {s : ↥S} {t : ↥T} {e : ↥T ↪ ↥S}

theorem profile_trim (a : Bool) (x : Profile)
    (h : Trim (N.row W ν r ω k S s) (N.row W ν r ω k T t) e (N.depth k.1))
    (he : ∀ j, (e j).val = j.val) :
    Trim (N.profileRow W ν r ω k a S s x) (N.profileRow W ν r ω k a T t x) e
      (N.depth k.1) := by
  refine ⟨h.root,h.pos,?_,?_,h.covers⟩
  · intro j b
    simp only [profileRow,family,he]
  · intro j b c
    simp only [profileRow,family,he]

theorem meanClose_of_budget
    (h : Trim (N.row W ν r ω k S s) (N.row W ν r ω k T t) e (N.depth k.1))
    (he : ∀ j, (e j).val = j.val) {n : ℕ}
    (hs : ∀ q : Fin n → ↥T, Grid.Included (N.row W ν r ω k T t) (N.depth k.1) n q →
      N.Separated r ω (!k.1) u inner S T q)
    (hE : 0 ≤ E) (hb : N.removalBudget W ν r ω k (!k.1) S T e (N.zone r ω u inner) E) :
    Trim.MeanClose Height.law.toMeasure (N.layerRow W ν r ω k (!k.1) S s)
      (N.layerRow W ν r ω k (!k.1) T t) e ν (N.depth k.1) n E := by
  rintro q ⟨η,hq⟩ b
  have hg := hs q hq
  exact Trim.mean_variation ν e (N.profile_plan W ν r ω k (!k.1) S s (N.depth k.1))
    (N.profile_plan W ν r ω k (!k.1) T t (N.depth k.1))
    (fun x => N.profile_trim W (!k.1) x h he) q b
    (B := N.zone r ω u inner) (fun x => hg.family_tuple W ν k (!k.1) x b)
    (k := N.k) (D := N.D) hE hb

def clusterPrice (k : ℕ) (W : Grid.Window) : ℝ :=
  Posterior.Cluster.meanCost (rate k W) (budget k W) * (2 * patchCapacity k) ^ 4

theorem clusterPrice_pos (k : ℕ) : 0 < clusterPrice k W :=
  mul_pos (Posterior.Cluster.meanCost_pos (rate_pos W k) (budget_one W k))
    (pow_pos (mul_pos two_pos (patchCapacity_pos _)) _)

theorem meanPrice_le (hc : N.Comparable) (hS : S ⊆ N.enlarged ω k) (hT : T ⊆ N.enlarged ω k)
    (E : ℝ) :
    Trim.meanPrice ↥S ↥T (rate N.k W) (budget N.k W) E ≤
      clusterPrice N.k W * N.depth k.1 ^ 12 * Real.sqrt E := by
  have hu := add_le_add (N.patch_dimension hc hS) (N.patch_dimension hc hT)
  have hv := pow_le_pow_left₀
    (add_nonneg (Grid.dimension_pos _).le (Grid.dimension_pos _).le) hu 4
  have hb := Posterior.Cluster.meanCost_pos (rate_pos W N.k) (budget_one W N.k)
  unfold Trim.meanPrice
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hb.le)
    (Real.sqrt_nonneg E)).trans_eq ?_
  unfold clusterPrice patchCapacity
  ring

theorem layerError_mean (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (hS : S ⊆ N.enlarged ω k) (hT : T ⊆ N.enlarged ω k)
    (h : Trim (N.row W ν r ω k S s) (N.row W ν r ω k T t) e (N.depth k.1))
    (he : ∀ j, (e j).val = j.val)
    (hs : ∀ {n : ℕ} (q : Fin n → ↥T),
       Grid.Included (N.row W ν r ω k T t) (N.depth k.1) n q →
         N.Separated r ω (!k.1) u inner S T q)
    (hE : 0 ≤ E) (hb : N.removalBudget W ν r ω k (!k.1) S T e (N.zone r ω u inner) E) :
    (∫ η, N.layerError W ν p r ω k (!k.1) S s T t η ∂Height.law.toMeasure) ≤
      scalePrice N.k * N.depth k.1 ^ 12 *
        (clusterPrice N.k W * N.depth k.1 ^ 12 * Real.sqrt E) := by
  have h₁ (η) := N.layer_regular W r ω k (!k.1) S s hν hc η
  have h₂ (n : ℕ) := N.meanClose_of_budget W h he (n := n) hs hE hb
  have h₃ := Trim.short_mean Height.law.toMeasure p
    (T := N.layerRow W ν r ω k (!k.1) S s)
    (U := N.layerRow W ν r ω k (!k.1) T t)
    (fun η => N.profile_trim W (!k.1) (Height.level N.k N.D η) h he)
    (N.layer_plan W ν r ω k (!k.1) S s (N.depth k.1))
    (N.layer_plan W ν r ω k (!k.1) T t (N.depth k.1))
    (rate_pos W N.k) (budget_one W N.k)
    (fun η => (h₁ η).signal ν (Or.inl rfl)) (fun η => (h₁ η).velocity)
    (fun η => (h₁ η).center) (N.depth_one k.1) (h₂ 2) (h₂ 3)
  have hp := scalePrice_pos N.k
  refine h₃.trans ((N.row_price hc hT (Trim.meanPrice_nonneg _ _ _
    (rate_pos W N.k) (budget_one W N.k))).trans ?_)
  exact mul_le_mul_of_nonneg_left (N.meanPrice_le W hc hS hT E) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
