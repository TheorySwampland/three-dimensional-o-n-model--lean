module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Coordinate
public import UniqueCFT.Analysis.Rigidity.Arc.Denominator

/-! The real stationary set of analytic generators detects exactly
the formal stationary arcs of the original drift. Detection uses
the same detector coordinates as the letter expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

open Filter Module Terminal Residue Residue.Fixed
open UniqueCFT.Rigidity.Arc (Dependent scalar scalar_zero)
open scoped Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {F : ι → MvPowerSeries ι ℂ} {g : κ → (ι → ℝ) → ℝ}

def Generates (F : ι → MvPowerSeries ι ℂ) (g : κ → (ι → ℝ) → ℝ) : Prop :=
  ∀ u, u ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔ Dependent F u

theorem Generates.test {R : Type} [CommRing R] [IsDomain R] (h : Generates F g)
    (a : MvPowerSeries ι ℂ →+* R) :
    (∀ i, a (F i) = 0) ↔ ∀ j, a (scalar (g j)) = 0 := by
  constructor
  · intro hf j
    have hi : Ideal.span (Set.range F) ≤ RingHom.ker a :=
      Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hf i)
    obtain ⟨n,hn⟩ := (h _).mp (Ideal.subset_span (Set.mem_range_self j))
    have hp : a ((scalar (g j))^(n+1)) = 0 := hi (Ideal.mul_le_left hn)
    rw [map_pow] at hp
    exact eq_zero_of_pow_eq_zero hp
  intro hg i
  have hi : Ideal.span (Set.range fun j => scalar (g j)) ≤ RingHom.ker a :=
    Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hg j)
  apply hi
  apply (h _).mpr
  refine ⟨0,?_⟩
  rw [pow_zero,pow_one,mul_one]
  exact Ideal.subset_span (Set.mem_range_self i)

theorem Generates.zero (h : Generates F g)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0) (j : κ) : g j 0 = 0 := by
  have he := (h.test MvPowerSeries.constantCoeff).mp hz j
  rwa [scalar_zero,Complex.ofReal_eq_zero] at he

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Basis ι ℝ X} {c : ℝ → X} {v : FormalMultilinearSeries ℝ ℝ X} {a : Arc ι}

theorem scalar_arc (hc : HasFPowerSeriesAt c v 0) (h₀ : c 0 = 0)
    (ha : IsLocalHom a) (hr : Represents a (chart b v)) {p : (ι → ℝ) → ℝ}
    (hp : AnalyticAt ℝ p 0) :
    a (scalar p) = 0 ↔ ∀ᶠ t in 𝓝 0, p (b.equivFunL (c t)) = 0 := by
  obtain ⟨w,hw⟩ := hp
  have hw' : HasFPowerSeriesAt p w ((b.equivFunL ∘ c) 0) := by
    rwa [Function.comp_apply,h₀,map_zero]
  have he := Restriction.expands_coeff (hw'.comp (chart_series b hc))
  have hh := scalar_coeff ha hr (chart_zero b hc h₀) hw
  constructor
  · intro h
    have hz : (w.comp (chart b v)).coeff = 0 := by
      funext n
      have ht := hh n
      rw [h,map_zero,eq_comm,Complex.ofReal_eq_zero] at ht
      exact ht
    rw [hz] at he
    filter_upwards [he] with t ht
    simp only [Pi.zero_apply,smul_zero] at ht
    exact ht.unique hasSum_zero
  intro h
  have he' : Expands (p ∘ b.equivFunL ∘ c) 0 := by
    filter_upwards [h] with t ht
    simp only [Function.comp_apply,ht,Pi.zero_apply,smul_zero]
    exact hasSum_zero
  have hz := he.unique he' .rfl
  ext n
  rw [hh,hz,Pi.zero_apply,Complex.ofReal_zero,map_zero]

variable [Fintype κ]

theorem Generates.arc (h : Generates F g) (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hc : HasFPowerSeriesAt c v 0) (h₀ : c 0 = 0)
    (ha : IsLocalHom a) (hr : Represents a (chart b v)) :
    (∀ i, a (F i) = 0) ↔ ∀ᶠ t in 𝓝 0, (fun j => g j (b.equivFunL (c t))) = 0 := by
  refine (h.test a.toRingHom).trans ?_
  constructor
  · intro h
    have hh := eventually_all.mpr fun j => (scalar_arc hc h₀ ha hr (hg j)).mp (h j)
    exact hh.mono fun _ hs => funext hs
  intro h j
  exact (scalar_arc hc h₀ ha hr (hg j)).mpr (h.mono fun _ ht => congrFun ht j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary
end
