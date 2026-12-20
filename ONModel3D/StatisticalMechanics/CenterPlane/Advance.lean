module

public import ONModel3D.StatisticalMechanics.CenterPlane.Wedge
public import ONModel3D.StatisticalMechanics.CenterPlane.Ratio
public import ONModel3D.StatisticalMechanics.CenterPlane.Band

/-! From the known upper band to the diamond in center-plane/diamond.md,
lines 28–36. Changing the spin at the update site preserves both the
plane ratio and the normal weight at the edge of the band. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory

def band (k l : Fin 3) (r : ℕ) : Set Site :=
  {x | x ∈ plane k ∧ |x l| < (r : ℤ)}

variable {N : ℕ+} {β : ℝ} {k l : Fin 3} {r : ℕ} {x y : Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem upper_band (hkl : k ≠ l) (r : ℕ) :
    upper k (band k l r) ∪ plane k = wedge k l r 1 := by
  rw [wedge_one, Set.union_comm]
  refine congrArg (plane k ∪ ·) ?_
  ext z
  constructor
  · rintro ⟨a, ⟨ha, hl⟩, rfl⟩
    simp [show a k = 0 from ha, hkl.symm, hl]
  · rintro ⟨hk, hl⟩
    refine ⟨z - Pi.single k 1, ⟨?_, ?_⟩, sub_add_cancel _ _⟩
    · simp [plane, hk]
    · simpa only [Pi.sub_apply, Pi.single_eq_of_ne hkl.symm, sub_zero] using hl

private theorem update_normal {ρ : Measure (SpinConfiguration N)} [IsFiniteMeasure ρ]
    (hkl : k ≠ l) (hx : x ∈ plane k) (hl : |x l| = (r : ℤ)) (u : Rot N)
    (hy : 1 ≤ y k) (hi : |y l| + y k < (r : ℤ)) (h : UpdatesAt β ρ y) :
    UpdatesAt β (reweight ρ (normalWeight β k x u)) y := by
  have hxk : x k = 0 := hx
  have hxy : x ≠ y := by rintro rfl; omega
  have hy' : x + Pi.single k 1 ≠ y := by
    intro he
    have he' : y l = x l := by rw [← he]; simp [hkl.symm]
    rw [he'] at hi
    omega
  refine h.withDensity (normalWeight β k x u).continuous.measurable
    (fun σ => (normalWeight_pos β k x u σ).le)
    ((normalWeight β k x u).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro σ τ he
  rw [normalWeight_apply, normalWeight_apply, he x hxy, he _ hy']

theorem advance_ratio (hβ : 0 < β) (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (hkl : k ≠ l) (hx : x ∈ plane k) (hl : |x l| = (r : ℤ)) (u : Rot N) (z : Ratio N k)
    (ha : AgreesOn (reweight μ.toMeasure (normalWeight β k x u))
      (reweight (z.law ν) (normalWeight β k x u)) (upper k (band k l r) ∪ plane k)) :
    AgreesOn (reweight μ.toMeasure (normalWeight β k x u))
      (reweight (z.law ν) (normalWeight β k x u)) (cap k l r) := by
  rw [upper_band hkl] at ha
  refine recover_cap hβ hkl ha
    (fun y hy hi => update_normal hkl hx hl u hy hi (updatesAt_gibbs hg y)) ?_
  intro y hy hi
  apply update_normal hkl hx hl u hy hi
  refine (updatesAt_gibbs hs y).withDensity z.measurable (fun σ => (z.bound σ).1)
    (z.integrable ν) (z.depends.mono ?_)
  intro a ha
  have hak : a k = 0 := ha
  change a ≠ y
  rintro rfl
  omega

theorem advance_plain (hβ : 0 < β) (hg : IsGibbsState β μ) (hs : IsGibbsState β ν)
    (hkl : k ≠ l) (ha : AgreesOn μ.toMeasure ν.toMeasure (upper k (band k l r) ∪ plane k)) :
    AgreesOn μ.toMeasure ν.toMeasure (cap k l r) := by
  rw [upper_band hkl] at ha
  exact recover_cap hβ hkl ha (fun y _ _ => updatesAt_gibbs hg y)
    (fun y _ _ => updatesAt_gibbs hs y)

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
