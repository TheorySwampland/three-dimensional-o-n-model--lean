module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelMatchingSite

/-! At a vertex the outflows of the two directions are the sum and
difference of the colour outflows. For the folded graph the second layer
uses the reverse of the second direction, so its incoming sign sum has
the opposite convention. On a crossing bond both directions coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

variable {Λ : Finset Site} {β : ℝ}

abbrev BoxTape (Λ : Finset Site) := ↥(incidentBonds Λ) → BondTape

def boxSideBond (x : ↥Λ) (i : Side) : ↥(incidentBonds Λ) :=
  ⟨sideBond x.val i,incident_mono (Finset.singleton_subset_iff.mpr x.property)
    (sideBond_mem x.val i)⟩

def boxSiteTape (x : ↥Λ) (u : BoxTape Λ) : SiteTape := fun i => u (boxSideBond x i)

theorem siteFlux_boxSiteTape (x : ↥Λ) (u : BoxTape Λ) (c : Colour) :
    siteFlux (boxSiteTape x u) c = divergence (extendCounts Λ (readCounts c u)) x.val := by
  have h (i : Side) : edgeFlux (boxSiteTape x u i) c =
      net (extendCounts Λ (readCounts c u)) (sideBond x.val i) := by
    have hi : sideBond x.val i ∈ incidentBonds Λ := (boxSideBond x i).property
    simp only [net,extendCounts,dite_eq_left hi]
    rfl
  simp only [siteFlux,h]
  rfl

/-- Arrival in the reflected layer, whose arrows have direction `-D`. -/
def reverseInbound (s : SiteTape) (j : HalfEdge (lengths s)) : Bool :=
  if j.1.2 then ((s j.1).2 j.2).2 else !((s j.1).2 j.2).2

theorem sum_reverseInbound (s : SiteTape) :
    ∑ j, sign (reverseInbound s j) = siteFlux s .red - siteFlux s .blue := by
  have hp (i : Fin 3) :
      ∑ j : Fin (lengths s (i,true)), sign (reverseInbound s ⟨(i,true),j⟩) =
        edgeFlux (s (i,true)) .red - edgeFlux (s (i,true)) .blue :=
    sum_D (s (i,true)).2
  have hn (i : Fin 3) :
      ∑ j : Fin (lengths s (i,false)), sign (reverseInbound s ⟨(i,false),j⟩) =
        -(edgeFlux (s (i,false)) .red - edgeFlux (s (i,false)) .blue) := by
    change (∑ j, sign (!((s (i,false)).2 j).2)) = _
    simp_rw [sign_not]
    rw [Finset.sum_neg_distrib]
    exact congrArg Neg.neg (sum_D (s (i,false)).2)
  rw [Fintype.sum_sigma,Fintype.sum_prod_type,siteFlux,siteFlux,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,hp,hn]
  ring

theorem tally_blue_ne_zero_iff (u : BondTape) (b : Bool) :
    tally u (.blue,b) ≠ 0 ↔ ∃ j, kind u.2 j = (.blue,b) := by
  rw [tally,counts,← Nat.pos_iff_ne_zero,Fintype.card_pos_iff]
  exact ⟨fun ⟨j⟩ => ⟨j.val,j.property⟩,fun ⟨j,h⟩ => ⟨⟨j,h⟩⟩⟩

def AlignedBoundary (u : BoxTape Λ) : Prop :=
  ∀ e : ↥(incidentBonds Λ), ¬(e.val.1 ∈ Λ ∧ target e.val ∈ Λ) →
    ∀ j, ((u e).2 j).1 = ((u e).2 j).2

theorem blueInside_iff_alignedBoundary (u : BoxTape Λ) :
    BlueInside (readCounts .blue u) ↔ AlignedBoundary u := by
  constructor
  · intro hb e he j
    by_contra hne
    apply he
    apply hb (e,((u e).2 j).1)
    refine (tally_blue_ne_zero_iff (u e) _).mpr ⟨j,?_⟩
    change (if ((u e).2 j).1 = ((u e).2 j).2 then Colour.red else .blue,((u e).2 j).1) = _
    rw [ite_eq_right hne]
  · intro h a ha
    by_contra he
    obtain ⟨j,hj⟩ := (tally_blue_ne_zero_iff (u a.1) a.2).mp ha
    have hr : kind (u a.1).2 j = (.red,((u a.1).2 j).1) := by
      change (if ((u a.1).2 j).1 = ((u a.1).2 j).2 then Colour.red else .blue,
        ((u a.1).2 j).1) = _
      rw [ite_eq_left (h a.1 he j)]
    rw [hr] at hj
    cases hj

/-- Prescribed outflows in the two original directions `A` and `D`.
The half-edge sums count arrivals minus departures in the folded graph. -/
def HasFlux (u : BoxTape Λ) (a d : ↥Λ → ℤ) : Prop :=
  (∀ x : ↥Λ, ∑ j, sign (inbound (boxSiteTape x u) j) = -a x) ∧
  (∀ x : ↥Λ, ∑ j, sign (reverseInbound (boxSiteTape x u) j) = d x) ∧
  AlignedBoundary u

theorem hasFlux_iff (u : BoxTape Λ) (d g : ↥Λ → ℤ) :
    HasFlux u (d+g) (d-g) ↔
      (∀ x : ↥Λ, divergence (extendCounts Λ (readCounts .red u)) x.val = d x) ∧
      (∀ x : ↥Λ, divergence (extendCounts Λ (readCounts .blue u)) x.val = g x) ∧
      BlueInside (readCounts .blue u) := by
  simp only [HasFlux,sum_inbound,sum_reverseInbound,siteFlux_boxSiteTape,Pi.add_apply,
    Pi.sub_apply,neg_inj,blueInside_iff_alignedBoundary]
  constructor
  · rintro ⟨ha,hd,h⟩
    refine ⟨fun x => ?_,fun x => ?_,h⟩
    · specialize ha x
      specialize hd x
      omega
    · specialize ha x
      specialize hd x
      omega
  · rintro ⟨hr,hb,h⟩
    exact ⟨fun x => by rw [hr x,hb x],fun x => by rw [hr x,hb x],h⟩

theorem numberedLaw_hasFlux (hβ : 0 ≤ β) (Λ : Finset Site) :
    ∀ᵐ u ∂(numberedLaw hβ Λ).toMeasure, HasFlux u 0 0 := by
  filter_upwards [numberedLaw_support hβ Λ] with u hu
  simpa only [add_zero,sub_zero] using (hasFlux_iff u 0 0).mpr hu

theorem HasFlux.balanced {u : BoxTape Λ} {a d : ↥Λ → ℤ} (h : HasFlux u a d)
    (x : ↥Λ) (hx : a x = 0) : Balanced (inbound (boxSiteTape x u)) := by
  rw [balanced_iff_sum_zero,h.1 x,hx,neg_zero]

theorem HasFlux.reverse_balanced {u : BoxTape Λ} {a d : ↥Λ → ℤ} (h : HasFlux u a d)
    (x : ↥Λ) (hx : d x = 0) : Balanced (reverseInbound (boxSiteTape x u)) := by
  rw [balanced_iff_sum_zero,h.2.1 x,hx]

theorem numberedMass_pos_iff (hβ : 0 < β) (d g : ↥Λ → ℤ) (u : BoxTape Λ) :
    0 < numberedMass β Λ d g u ↔ HasFlux u (d+g) (d-g) := by
  rw [hasFlux_iff,numberedMass]
  split
  · rename_i h
    refine iff_of_true (div_pos ?_ (mul_pos (partition_pos _ _ _) (partition_pos _ _ _))) h
    rw [weight]
    exact Finset.prod_pos fun _ _ => div_pos (pow_pos (half_pos hβ) _) (by positivity)
  · rename_i h
    exact iff_of_false (lt_irrefl _) h

theorem numberedMass_eq_of_flux (β : ℝ) {d g d' g' : ↥Λ → ℤ} {u v : BoxTape Λ}
    (hu : HasFlux u (d+g) (d-g)) (hv : HasFlux v (d'+g') (d'-g'))
    (hlen : ∀ e, (u e).1 = (v e).1) :
    numberedMass β Λ d g u = numberedMass β Λ d' g' v := by
  rw [numberedMass,ite_eq_left ((hasFlux_iff u d g).mp hu),
    numberedMass,ite_eq_left ((hasFlux_iff v d' g').mp hv),funext hlen]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
