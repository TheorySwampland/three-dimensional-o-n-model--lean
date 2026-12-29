module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Trial
import Mathlib.Tactic.ByContra

/-! A finite sum of separated smooth products suffices to test every
continuous weight supported off the collision set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical MeasureTheory Filter QFTInfra.Foundation
open scoped Topology
namespace Response

variable {n : ℕ} {U : Set (Point 2)} {K S : Set (Config 2 n)}
    {ι : Type*} {l : Filter ι} {μ : Measure (Config 2 n)}
    {F : ι → Config 2 n → ℝ} {f w : Config 2 n → ℝ}

private def coordinate (K : Set (Config 2 n)) (p : Fin n × Fin 3) : C(↥K,ℝ) :=
  ⟨fun x => x.val p.1 p.2,
    (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_subtypeVal)⟩

private theorem separates (K : Set (Config 2 n)) :
    (Algebra.adjoin ℝ (Set.range (coordinate K))).SeparatesPoints := by
  intro x y hxy
  have hn : ∃ i j, x.val i j ≠ y.val i j := by
    by_contra! h
    exact hxy (Subtype.ext (funext fun i => funext fun j => h i j))
  obtain ⟨i,j,hij⟩ := hn
  exact ⟨_,⟨_,Algebra.subset_adjoin (Set.mem_range_self (i,j)),rfl⟩,hij⟩

private def restricted (K : Set (Config 2 n)) (g : Fin n → RealTest) : C(↥K,ℝ) :=
  ⟨fun x => tensor g x.val,(tensor_continuous g).comp continuous_subtypeVal⟩

private def trials (U : Set (Point 2)) (K S : Set (Config 2 n)) : Set C(↥K,ℝ) :=
  {v | ∃ g : Fin n → RealTest, Trial U g ∧ tsupport (tensor g) ⊆ S ∧ v = restricted K g}

private theorem multiply :
    ∀ a ∈ Set.range (coordinate K), ∀ b ∈ trials U K S, a*b ∈ trials U K S := by
  rintro _ ⟨⟨i,j⟩,rfl⟩ _ ⟨g,hg,hS,rfl⟩
  obtain ⟨v,hv,hs,h⟩ := hg.coord i j
  refine ⟨v,hv,hs.trans hS,?_⟩
  ext z
  exact (h z).symm

theorem approximate (hK : IsCompact K)
    (ht : ∀ g : Fin n → RealTest, Trial U g → Tested l μ F f (tensor g))
    (hS : S ⊆ safe U n) (hw : Continuous w) (hs : tsupport w ⊆ interior S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ v, Tested l μ F f v ∧ (∀ x, x ∉ S → v x = 0) ∧ ∀ x ∈ K, |w x - v x| < ε := by
  refine represent hK (separates K) (multiply (S := S) (U := U)) ?_ hw ?_ he
  · rintro _ ⟨g,hg,hu,rfl⟩
    refine ⟨_,ht g hg,fun z hz => ?_,fun _ => rfl⟩
    exact not_not.mp fun h => hz (hu (subset_tsupport _ h))
  intro x hx
  obtain ⟨g,hg,hu,h⟩ := local_trial (hs (subset_tsupport w hx)) hS
  exact ⟨_,⟨g,hg,hu,rfl⟩,h⟩

theorem continuous_test [IsFiniteMeasure μ] (hK : IsCompact K)
    (hk : ∀ᵐ z ∂μ, z ∈ K) (hU : IsOpen U) {M : ℝ}
    (hF : ∀ᶠ i in l, MemLp (F i) 2 μ ∧ cost μ (F i) ≤ M)
    (hf : ContinuousOn f (safe U n))
    (ht : ∀ g : Fin n → RealTest, Trial U g → Tested l μ F f (tensor g))
    (hw : Continuous w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ safe U n) :
    Tested l μ F f w := by
  obtain ⟨A,hA,ha,hu⟩ := exists_compact_between hc (safe_open hU n) hs
  refine uniform_local hF hA (hf.mono hu) hw (ha.trans interior_subset) ?_
  intro ε he
  obtain ⟨v,hv,hv',hb⟩ := approximate hK ht hu hw ha he
  exact ⟨v,hv,hv',hk.mono hb⟩

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
