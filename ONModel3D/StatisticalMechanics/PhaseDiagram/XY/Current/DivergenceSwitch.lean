module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceDirection

/-! Reversing `A` on selected interior copies. At a site with a retained
pairing the selected signed sum is zero when both halves of each pair
are selected together. At an opened endpoint it is the sign of the
unique selected tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

variable {Λ : Finset Site}

/-- A mask uses permanent copy numbers and is independent of their directions. -/
abbrev BoxMask (Λ : Finset Site) := ↥(incidentBonds Λ) → ℕ → Bool

def InternalMask (M : BoxMask Λ) : Prop :=
  ∀ e : ↥(incidentBonds Λ), ¬(e.val.1 ∈ Λ ∧ target e.val ∈ Λ) → ∀ n, M e n = false

def switchTape (m : ℕ → Bool) (u : BondTape) : BondTape :=
  ⟨u.1,flipFirst (Finset.univ.filter fun j : Fin u.1 => m j.val) u.2⟩

theorem switchTape_involutive (m : ℕ → Bool) : Function.Involutive (switchTape m) := by
  rintro ⟨n,t⟩
  exact congrArg (Sigma.mk (β := Tape) n)
    (flipFirst_involutive (Finset.univ.filter fun j : Fin n => m j.val) t)

theorem switchTape_first (m : ℕ → Bool) (u : BondTape) (j : Fin u.1) :
    ((switchTape m u).2 j).1 = if m j.val then !((u.2 j).1) else (u.2 j).1 := by
  simp only [switchTape,flipFirst,Finset.mem_filter,Finset.mem_univ,true_and]
  split <;> rfl

theorem switchTape_second (m : ℕ → Bool) (u : BondTape) (j : Fin u.1) :
    ((switchTape m u).2 j).2 = (u.2 j).2 :=
  flipFirst_second _ _ _

def switchBox (M : BoxMask Λ) (u : BoxTape Λ) : BoxTape Λ :=
  fun e => switchTape (M e) (u e)

theorem switchBox_involutive (M : BoxMask Λ) : Function.Involutive (switchBox M) :=
  fun u => funext fun e => switchTape_involutive (M e) (u e)

def siteMask (M : BoxMask Λ) (x : ↥Λ) {n : Side → ℕ} (j : HalfEdge n) : Bool :=
  M (boxSideBond x j.1) j.2.val

private theorem switch_sign (b m a : Bool) :
    (if b then !(if m then !a else a) else if m then !a else a) =
      if m then !(if b then !a else a) else if b then !a else a := by
  cases b <;> cases m <;> rfl

theorem inbound_switchBox (M : BoxMask Λ) (u : BoxTape Λ) (x : ↥Λ)
    (j : HalfEdge (lengths (boxSiteTape x u))) :
    inbound (boxSiteTape x (switchBox M u)) j =
      if siteMask M x j then !(inbound (boxSiteTape x u) j) else inbound (boxSiteTape x u) j := by
  have h := switchTape_first (M (boxSideBond x j.1)) (u (boxSideBond x j.1)) j.2
  exact (congrArg (fun b : Bool => if j.1.2 then !b else b) h).trans
    (switch_sign j.1.2 (siteMask M x j) _)

theorem reverseInbound_switchBox (M : BoxMask Λ) (u : BoxTape Λ) (x : ↥Λ)
    (j : HalfEdge (lengths (boxSiteTape x u))) :
    reverseInbound (boxSiteTape x (switchBox M u)) j = reverseInbound (boxSiteTape x u) j := by
  exact congrArg (fun b : Bool => if j.1.2 then b else !b)
    (switchTape_second (M (boxSideBond x j.1)) (u (boxSideBond x j.1)) j.2)

theorem AlignedBoundary.switchBox {M : BoxMask Λ} {u : BoxTape Λ}
    (hu : AlignedBoundary u) (hm : InternalMask M) : AlignedBoundary (switchBox M u) := by
  intro e he j
  refine (switchTape_first (M e) (u e) j).trans
    (Eq.trans ?_ (switchTape_second (M e) (u e) j).symm)
  rw [hm e he]
  exact hu e he j

def selectedIn (M : BoxMask Λ) (u : BoxTape Λ) (x : ↥Λ) : ℤ :=
  ∑ j : HalfEdge (lengths (boxSiteTape x u)),
    if siteMask M x j then sign (inbound (boxSiteTape x u) j) else 0

theorem sum_inbound_switchBox (M : BoxMask Λ) (u : BoxTape Λ) (x : ↥Λ) :
    ∑ j, sign (inbound (boxSiteTape x (switchBox M u)) j) =
      (∑ j, sign (inbound (boxSiteTape x u) j)) - 2 * selectedIn M u x := by
  rw [selectedIn,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  refine (congrArg sign (inbound_switchBox M u x j)).trans ?_
  split
  · rw [sign_not]
    ring
  · ring

theorem Fits.switchBox {M : BoxMask Λ} {u : BoxTape Λ} {x : ↥Λ} {w : SitePair}
    (hw : Fits (boxSiteTape x u) w)
    (hm : ∀ j, siteMask M x (w.2.val j) = siteMask M x j) :
    Fits (boxSiteTape x (switchBox M u)) w := by
  obtain ⟨p,hp,rfl⟩ := hw
  refine ⟨p,?_,rfl⟩
  intro j
  exact (inbound_switchBox M u x (p.val j)).trans
    ((compatible_flip hp (siteMask M x) hm j).trans (congrArg Bool.not
      (inbound_switchBox M u x j)).symm)

theorem selectedIn_zero_of_fits {M : BoxMask Λ} {u : BoxTape Λ} {x : ↥Λ} {w : SitePair}
    (hw : Fits (boxSiteTape x u) w)
    (hm : ∀ j, siteMask M x (w.2.val j) = siteMask M x j) : selectedIn M u x = 0 := by
  have h := (balanced_iff_sum_zero _).mp (hw.switchBox hm).balanced
  rw [sum_inbound_switchBox,(balanced_iff_sum_zero _).mp hw.balanced] at h
  omega

theorem selectedIn_single {M : BoxMask Λ} {u : BoxTape Λ} {x : ↥Λ}
    (j : HalfEdge (lengths (boxSiteTape x u)))
    (hj : ∀ i : HalfEdge (lengths (boxSiteTape x u)), siteMask M x i = true ↔ i = j) :
    selectedIn M u x = sign (inbound (boxSiteTape x u) j) := by
  rw [selectedIn,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [ite_eq_left ((hj j).mpr rfl)]
  · intro i _ hi
    rw [ite_eq_right (mt (hj i).mp hi)]

theorem HasFlux.switchBox {M : BoxMask Λ} {u : BoxTape Λ} (hu : HasFlux u 0 0)
    (hm : InternalMask M) :
    HasFlux (switchBox M u) (selectedIn M u + selectedIn M u) (selectedIn M u - selectedIn M u) := by
  refine ⟨fun x => ?_,fun x => ?_,hu.2.2.switchBox hm⟩
  · rw [sum_inbound_switchBox,hu.1 x,Pi.zero_apply,Pi.add_apply]
    ring
  · rw [sub_self]
    have he : reverseInbound (boxSiteTape x (Label.switchBox M u)) =
        reverseInbound (boxSiteTape x u) := funext (reverseInbound_switchBox M u x)
    rw [he]
    exact hu.2.1 x

/-- The selected signed arrival at each site becomes the divergence of
each colour. In particular a segment with signed arrivals `x - y` lands
in the two dipole sectors with exactly the original weight. -/
theorem numberedMass_switchBox (β : ℝ) {M : BoxMask Λ} {u : BoxTape Λ} {d : ↥Λ → ℤ}
    (hu : HasFlux u 0 0) (hm : InternalMask M) (hd : ∀ x, selectedIn M u x = d x) :
    numberedMass β Λ 0 0 u = numberedMass β Λ d d (switchBox M u) := by
  apply numberedMass_eq_of_flux β
  · simpa only [add_zero,sub_zero] using hu
  · rw [← funext hd]
    exact hu.switchBox hm
  · exact fun _ => rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
