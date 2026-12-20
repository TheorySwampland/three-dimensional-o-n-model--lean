module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceFold

/-! Conditional on the numbered copies, both layers are paired
independently away from the marks. In any sector with sources confined
to the marks the mass over a fixed base is constant on the admissible
orientations and zero elsewhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory ProbabilityTheory

variable {Λ T : Finset Site} {β : ℝ}

def reflectedKernel (h : T ⊆ Λ) : Kernel (Decorated Λ T) (↥T → SitePair) where
  toFun p := boxPairingKernel h (reverseBox p.1)
  measurable' := measurable_of_countable _

instance (h : T ⊆ Λ) : IsMarkovKernel (reflectedKernel h) where
  isProbabilityMeasure p := inferInstanceAs
    (IsProbabilityMeasure (boxPairingKernel h (reverseBox p.1)))

def foldedLaw (hβ : 0 ≤ β) (Λ T : Finset Site) (h : T ⊆ Λ) :
    ProbabilityMeasure (Folded Λ T) :=
  ⟨(decoratedLaw hβ Λ T h).toMeasure ⊗ₘ reflectedKernel h,inferInstance⟩

theorem foldedLaw_fst (hβ : 0 ≤ β) (h : T ⊆ Λ) :
    MeasurePreserving Prod.fst (foldedLaw hβ Λ T h).toMeasure
      (decoratedLaw hβ Λ T h).toMeasure :=
  ⟨measurable_fst,Measure.fst_compProd _ _⟩

def foldedMass (β : ℝ) (Λ T : Finset Site) (h : T ⊆ Λ) (d g : ↥Λ → ℤ)
    (p : Folded Λ T) : ℝ :=
  decoratedMass β Λ T h d g p.1 * (boxPairingKernel h (reverseBox p.1.1)).real {p.2}

theorem foldedLaw_singleton (hβ : 0 ≤ β) (h : T ⊆ Λ) (p : Folded Λ T) :
    (foldedLaw hβ Λ T h).toMeasure.real {p} = foldedMass β Λ T h 0 0 p := by
  rcases p with ⟨u,w⟩
  change ((decoratedLaw hβ Λ T h).toMeasure ⊗ₘ reflectedKernel h).real {(u,w)} =
    decoratedMass β Λ T h 0 0 u * (reflectedKernel h u).real {w}
  rw [← decoratedLaw_singleton hβ,measureReal_def,← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton,ENNReal.toReal_mul]
  exact mul_comm _ _

theorem foldedMass_nonneg (hβ : 0 ≤ β) (h : T ⊆ Λ) (d g : ↥Λ → ℤ)
    (p : Folded Λ T) : 0 ≤ foldedMass β Λ T h d g p :=
  mul_nonneg (decoratedMass_nonneg hβ h d g p.1) measureReal_nonneg

theorem hasSum_foldedMass_site (hβ : 0 ≤ β) (h : T ⊆ Λ) (x : ↥Λ) (q : ℕ) :
    HasSum (foldedMass β Λ T h (Pi.single x (q : ℤ)) 0)
      (moment (plusLaw β Λ) (siteCharge x.val ^ q)).re := by
  let d : ↥Λ → ℤ := Pi.single x (q : ℤ)
  have hs := hasSum_decoratedMass hβ h (hasSum_numberedMass_site hβ x q)
  have hw (p : Decorated Λ T) :
      HasSum (fun w => foldedMass β Λ T h d 0 (p,w)) (decoratedMass β Λ T h d 0 p) := by
    simpa only [foldedMass,mul_one] using
      (hasSum_real_atom (boxPairingKernel h (reverseBox p.1))).mul_left
        (decoratedMass β Λ T h d 0 p)
  have ht : Summable (foldedMass β Λ T h d 0) :=
    (summable_prod_of_nonneg (foldedMass_nonneg hβ h d 0)).mpr
      ⟨fun p => (hw p).summable,hs.summable.congr fun p => (hw p).tsum_eq.symm⟩
  exact ht.hasSum_iff.mpr ((ht.hasSum.prod_fiberwise hw).unique hs)

theorem boxPairingKernel_factor {h : T ⊆ Λ} {u : BoxTape Λ} {w : ↥T → SitePair}
    (hw : BoxFits h u w) : (boxPairingKernel h u).real {w} = pairingFactor w := by
  rw [boxPairingKernel_mass,pairingFactor]
  exact Finset.prod_congr rfl fun x _ => siteLaw_mass (hw x)

theorem foldedMass_support {h : T ⊆ Λ} {d g : ↥Λ → ℤ} {p : Folded Λ T}
    (hz : ∀ z : ↥T, d ⟨z.val,h z.property⟩ = 0 ∧ g ⟨z.val,h z.property⟩ = 0)
    (hp : foldedMass β Λ T h d g p ≠ 0) :
    HasFlux p.1.1 (d+g) (d-g) ∧ BoxFits h p.1.1 p.1.2 ∧ BoxFits h (reverseBox p.1.1) p.2 := by
  rw [foldedMass,decoratedMass,mul_ne_zero_iff,mul_ne_zero_iff] at hp
  obtain ⟨⟨hu,hw⟩,hw'⟩ := hp
  have hf : HasFlux p.1.1 (d+g) (d-g) := by
    rw [hasFlux_iff]
    rw [numberedMass] at hu
    split at hu
    · assumption
    · exact (hu rfl).elim
  refine ⟨hf,?_,?_⟩
  · have hb (z : ↥T) : Balanced (inbound (boxSiteTape ⟨z.val,h z.property⟩ p.1.1)) :=
      hf.balanced _ (by rw [Pi.add_apply,(hz z).1,(hz z).2,add_zero])
    exact ae_iff_of_countable.mp (boxPairingKernel_fits h p.1.1 hb) p.1.2
      ((measureReal_ne_zero_iff).mp hw)
  · have hb (z : ↥T) : Balanced (inbound (boxSiteTape ⟨z.val,h z.property⟩ (reverseBox p.1.1))) :=
      hf.reverseBox_balanced _ (by rw [Pi.sub_apply,(hz z).1,(hz z).2,sub_zero])
    exact ae_iff_of_countable.mp (boxPairingKernel_fits h (reverseBox p.1.1) hb) p.2
      ((measureReal_ne_zero_iff).mp hw')

theorem foldedLaw_support (hβ : 0 ≤ β) (h : T ⊆ Λ) :
    ∀ᵐ p ∂(foldedLaw hβ Λ T h).toMeasure,
      HasFlux p.1.1 0 0 ∧ BoxFits h p.1.1 p.1.2 ∧ BoxFits h (reverseBox p.1.1) p.2 := by
  have : Countable (Decorated Λ T) := inferInstance
  refine ae_iff_of_countable.mpr fun p hp => ?_
  have he := (measureReal_ne_zero_iff).mpr hp
  rw [foldedLaw_singleton] at he
  simpa only [add_zero,sub_zero] using foldedMass_support (fun _ => ⟨rfl,rfl⟩) he

theorem foldedLaw_matches (hβ : 0 ≤ β) (h : T ⊆ Λ) :
    ∀ᵐ p ∂(foldedLaw hβ Λ T h).toMeasure,
      Segment.Matches h (foldBase p).1.1 (foldBase p).1.2 ∧
        Segment.Matches h (foldBase p).1.1 (foldBase p).2 := by
  filter_upwards [foldedLaw_support hβ h] with p hp
  exact ⟨Segment.matches_of_fits hp.2.1,Segment.matches_of_fits (u := reverseBox p.1.1) hp.2.2⟩

open scoped Classical in
theorem foldedMass_pack (β : ℝ) {h : T ⊆ Λ} {d g : ↥Λ → ℤ}
    (hz : ∀ z : ↥T, d ⟨z.val,h z.property⟩ = 0 ∧ g ⟨z.val,h z.property⟩ = 0)
    (b : FoldBase Λ T) (a : FoldChoice b.1.1) :
    foldedMass β Λ T h d g (packFold b a) =
      if FoldAccept h b d g a then foldWeight β b else 0 := by
  split
  · rename_i ha
    change numberedMass β Λ d g (packTape b.1.1 a) *
        (boxPairingKernel h (packTape b.1.1 a)).real {b.1.2} *
        (boxPairingKernel h (reverseBox (packTape b.1.1 a))).real {b.2} = _
    rw [boxPairingKernel_factor ha.2.1,boxPairingKernel_factor ha.2.2,numberedMass,
      ite_eq_left ((hasFlux_iff _ d g).mp ha.1)]
    rfl
  · rename_i ha
    by_contra hp
    exact ha (foldedMass_support hz hp)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
