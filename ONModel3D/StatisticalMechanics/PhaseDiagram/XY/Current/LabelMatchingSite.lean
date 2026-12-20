module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelMatching

/-! The local data of a site have a countable state space. The six
multiplicities determine the set of half-edges and are retained in the
pairing record. The entrance direction is read from the first orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory
open scoped ENNReal

/-- The positive side is the bond with reference source at the site. -/
abbrev Side := Fin 3 × Bool

abbrev SiteTape := Side → BondTape

abbrev HalfEdge (n : Side → ℕ) := Σ i, Fin (n i)

abbrev SitePair := Σ n : Side → ℕ, Pairing (HalfEdge n)

instance (n : Side → ℕ) : MeasurableSingletonClass (HalfEdge n) where
  measurableSet_singleton j := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro i
    change MeasurableSet ((Sigma.mk (β := fun i => Fin (n i)) i) ⁻¹' {j})
    exact .of_discrete

instance : MeasurableSingletonClass SitePair where
  measurableSet_singleton w := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet ((Sigma.mk (β := fun n => Pairing (HalfEdge n)) n) ⁻¹' {w})
    exact .of_discrete

theorem card_halfEdge (n : Side → ℕ) : Fintype.card (HalfEdge n) = ∑ i, n i := by
  simp [HalfEdge]

def sideBond (x : Site) (i : Side) : LatticeBond :=
  (if i.2 then x else x - Pi.single i.1 1,i.1)

theorem sideBond_mem (x : Site) (i : Side) : sideBond x i ∈ incidentBonds {x} := by
  rcases i with ⟨i,b⟩
  cases b
  · exact mem_incident.mpr (.inr (by simp [sideBond,target]))
  · exact mem_incident.mpr (.inl (Finset.mem_singleton_self _))

def siteTape (x : Site) (u : LatticeBond → BondTape) : SiteTape :=
  fun i => u (sideBond x i)

theorem measurable_siteTape (x : Site) : Measurable (siteTape x) :=
  Measurable.of_eval fun i => measurable_pi_apply (sideBond x i)

theorem siteTape_congr (x : Site) {u v : LatticeBond → BondTape}
    (h : ∀ e ∈ incidentBonds {x}, u e = v e) : siteTape x u = siteTape x v :=
  funext fun i => h _ (sideBond_mem x i)

theorem siteTape_shift (x y : Site) (u : LatticeBond → BondTape) :
    siteTape x (fun e => u (y + e.1,e.2)) = siteTape (y+x) u := by
  funext i
  rcases i with ⟨i,b⟩
  cases b <;> simp [siteTape,sideBond,add_sub_assoc]

def lengths (s : SiteTape) (i : Side) : ℕ := (s i).1

def inbound (s : SiteTape) (j : HalfEdge (lengths s)) : Bool :=
  if j.1.2 then !((s j.1).2 j.2).1 else ((s j.1).2 j.2).1

def edgeFlux (u : BondTape) (c : Colour) : ℤ :=
  (tally u (c,true) : ℤ) - tally u (c,false)

def siteFlux (s : SiteTape) (c : Colour) : ℤ :=
  ∑ i : Fin 3, (edgeFlux (s (i,true)) c - edgeFlux (s (i,false)) c)

theorem siteFlux_eq_of_tally (x : Site) (u : LatticeBond → BondTape)
    (c : Colour) (r : Arrow LatticeBond → ℕ)
    (h : ∀ e d, tally (u e) (c,d) = r (e,d)) :
    siteFlux (siteTape x u) c = ∑ i : Fin 3,
      (((r ((x,i),true) : ℤ) - r ((x,i),false)) -
       ((r ((x - Pi.single i 1,i),true) : ℤ) - r ((x - Pi.single i 1,i),false))) := by
  simp only [siteFlux,edgeFlux,siteTape,h]
  rfl

private theorem sum_positive_side (s : SiteTape) (i : Fin 3) :
    ∑ j : Fin (lengths s (i,true)), sign (inbound s ⟨(i,true),j⟩) =
      -(edgeFlux (s (i,true)) .red + edgeFlux (s (i,true)) .blue) := by
  change (∑ j, sign (!((s (i,true)).2 j).1)) = _
  simp_rw [sign_not]
  rw [Finset.sum_neg_distrib]
  exact congrArg Neg.neg (sum_A (s (i,true)).2)

private theorem sum_negative_side (s : SiteTape) (i : Fin 3) :
    ∑ j : Fin (lengths s (i,false)), sign (inbound s ⟨(i,false),j⟩) =
      edgeFlux (s (i,false)) .red + edgeFlux (s (i,false)) .blue :=
  sum_A (s (i,false)).2

theorem sum_inbound (s : SiteTape) :
    ∑ j, sign (inbound s j) = -(siteFlux s .red + siteFlux s .blue) := by
  rw [Fintype.sum_sigma,Fintype.sum_prod_type,siteFlux,siteFlux,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,sum_positive_side,sum_negative_side]
  ring

theorem balanced_of_flux_zero {s : SiteTape} (hr : siteFlux s .red = 0)
    (hb : siteFlux s .blue = 0) : Balanced (inbound s) := by
  rw [balanced_iff_sum_zero,sum_inbound,hr,hb,add_zero,neg_zero]

/-- Both the multiplicities and the pairing must agree with the given tapes. -/
def Fits (s : SiteTape) (w : SitePair) : Prop :=
  ∃ p : Pairing (HalfEdge (lengths s)), Compatible (inbound s) p ∧
    (⟨lengths s,p⟩ : SitePair) = w

theorem fits_iff (s : SiteTape) (p : Pairing (HalfEdge (lengths s))) :
    Fits s ⟨lengths s,p⟩ ↔ Compatible (inbound s) p := by
  constructor
  · rintro ⟨q,hq,h⟩
    have hqp : q = p := sigma_mk_injective (β := fun n => Pairing (HalfEdge n)) h
    exact hqp ▸ hq
  · exact fun hp => ⟨p,hp,rfl⟩

theorem Fits.length {s : SiteTape} {w : SitePair} (h : Fits s w) : w.1 = lengths s := by
  obtain ⟨p,_,rfl⟩ := h
  rfl

theorem Fits.balanced {s : SiteTape} {w : SitePair} (h : Fits s w) : Balanced (inbound s) := by
  obtain ⟨p,hp,_⟩ := h
  exact balanced_of_compatible hp

theorem measurableSet_fits : MeasurableSet {z : SiteTape × SitePair | Fits z.1 z.2} :=
  MeasurableSet.of_discrete

def emptyPair : SitePair := ⟨fun _ => 0,id,fun _ => rfl,fun j => Fin.elim0 j.2⟩

def emptyPairLaw : ProbabilityMeasure SitePair := ⟨Measure.dirac emptyPair,inferInstance⟩

/-- A total probability kernel. The value off the balanced set is a
dummy law. The support and mass identities below only use balanced inputs. -/
def siteLaw (s : SiteTape) : ProbabilityMeasure SitePair :=
  if h : Balanced (inbound s) then
    (matchingLaw h).map (Sigma.mk (β := fun n => Pairing (HalfEdge n)) (lengths s))
  else emptyPairLaw

theorem measurable_siteLaw : Measurable siteLaw := measurable_of_countable _

variable {s : SiteTape} {w : SitePair}

theorem siteLaw_eq (h : Balanced (inbound s)) :
    siteLaw s =
      (matchingLaw h).map (Sigma.mk (β := fun n => Pairing (HalfEdge n)) (lengths s)) := by
  unfold siteLaw
  split
  · rfl
  · contradiction

theorem siteLaw_ae (h : Balanced (inbound s)) : ∀ᵐ w ∂(siteLaw s).toMeasure, Fits s w := by
  rw [siteLaw_eq h,ProbabilityMeasure.toMeasure_map,
    ae_map_iff (measurable_of_countable _).aemeasurable MeasurableSet.of_discrete]
  exact (matchingLaw_ae h).mono fun p hp => ⟨p,hp,rfl⟩

open scoped Classical in
theorem siteLaw_singleton (h : Balanced (inbound s)) (w : SitePair) :
    (siteLaw s).toMeasure {w} =
      if Fits s w then ((Fintype.card (HalfEdge w.1) / 2).factorial : ℝ≥0∞)⁻¹ else 0 := by
  let f : Pairing (HalfEdge (lengths s)) → SitePair :=
    Sigma.mk (β := fun n => Pairing (HalfEdge n)) (lengths s)
  have hi : Function.Injective f := sigma_mk_injective
  rw [siteLaw_eq h,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_of_countable f) (measurableSet_singleton w)]
  by_cases hw : w ∈ Set.range f
  · obtain ⟨p,rfl⟩ := hw
    have he : f ⁻¹' {f p} = {p} := by
      ext q
      exact hi.eq_iff
    rw [he,matchingLaw_singleton]
    change _ = if Fits s ⟨lengths s,p⟩ then
      ((Fintype.card (HalfEdge (lengths s)) / 2).factorial : ℝ≥0∞)⁻¹ else 0
    simp only [fits_iff]
  · have hn : ¬Fits s w := by
      rintro ⟨p,_,hp⟩
      exact hw ⟨p,hp⟩
    rw [Set.preimage_singleton_eq_empty.mpr hw,measure_empty,ite_eq_right hn]

theorem siteLaw_mass (hw : Fits s w) :
    (siteLaw s).toMeasure.real {w} = (((∑ i, w.1 i) / 2).factorial : ℝ)⁻¹ := by
  rw [measureReal_def,siteLaw_singleton hw.balanced,ite_eq_left hw,card_halfEdge,
    ENNReal.toReal_inv,ENNReal.toReal_natCast]

theorem siteLaw_mass_eq {s' : SiteTape} (h : Fits s w) (h' : Fits s' w) :
    (siteLaw s).toMeasure.real {w} = (siteLaw s').toMeasure.real {w} := by
  rw [siteLaw_mass h,siteLaw_mass h']

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
