module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceDecorated

/-! A connecting piece has one selected half-edge at each mark, with
opposite signs. Every other selected half-edge has its partner selected
as well. Selecting from lengths and pairings makes reversal involutive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

variable {Λ T : Finset Site}

def JoinMask (h : T ⊆ Λ) (x y : ↥Λ) (u : BoxTape Λ) (w : ↥T → SitePair)
    (M : BoxMask Λ) : Prop :=
  InternalMask M ∧ ClosedOn h M w ∧
    ∃ j : HalfEdge (lengths (boxSiteTape x u)), ∃ k : HalfEdge (lengths (boxSiteTape y u)),
      (∀ i : HalfEdge (lengths (boxSiteTape x u)), siteMask M x i = true ↔ i = j) ∧
      (∀ i : HalfEdge (lengths (boxSiteTape y u)), siteMask M y i = true ↔ i = k) ∧
      inbound (boxSiteTape y u) k = !(inbound (boxSiteTape x u) j)

private theorem eq_dipole_of_values {x y : ↥Λ} (hxy : x ≠ y) {d : ↥Λ → ℤ}
    (hx : d x = 1) (hy : d y = -1) (ho : ∀ z, z ≠ x → z ≠ y → d z = 0) :
    d = dipole x y := by
  funext z
  rw [dipole,Pi.sub_apply]
  by_cases hzx : z = x
  · subst z
    rw [hx,Pi.single_eq_same,Pi.single_eq_of_ne hxy,sub_zero]
  by_cases hzy : z = y
  · subst z
    rw [hy,Pi.single_eq_of_ne hxy.symm,Pi.single_eq_same,zero_sub]
  rw [ho z hzx hzy,Pi.single_eq_of_ne hzx,Pi.single_eq_of_ne hzy,sub_zero]

theorem JoinMask.dipole_or {h : T ⊆ Λ} {x y : ↥Λ} {u : BoxTape Λ}
    {w : ↥T → SitePair} {M : BoxMask Λ}
    (hm : JoinMask h x y u w M) (hxy : x ≠ y)
    (hall : ∀ z : ↥Λ, z ≠ x → z ≠ y → z.val ∈ T) (hw : BoxFits h u w) :
    selectedIn M u = dipole x y ∨ selectedIn M u = dipole y x := by
  obtain ⟨_,hc,j,k,hj,hk,hop⟩ := hm
  have ho (z : ↥Λ) (hzx : z ≠ x) (hzy : z ≠ y) : selectedIn M u z = 0 :=
    selectedIn_zero_of_fits (hw ⟨z.val,hall z hzx hzy⟩) (hc _)
  have hx := selectedIn_single (M := M) (u := u) (x := x) j hj
  have hy := selectedIn_single (M := M) (u := u) (x := y) k hk
  rw [hop,sign_not] at hy
  cases he : inbound (boxSiteTape x u) j
  · rw [he,sign_false] at hx
    rw [he,sign_false,neg_neg] at hy
    exact Or.inr (eq_dipole_of_values hxy.symm hy hx fun z hzy hzx => ho z hzx hzy)
  · rw [he,sign_true] at hx
    rw [he,sign_true] at hy
    exact Or.inl (eq_dipole_of_values hxy hx hy ho)

abbrev MaskRule (Λ T : Finset Site) :=
  (↥(incidentBonds Λ) → ℕ) → (↥T → SitePair) → BoxMask Λ

def switchDecorated (M : MaskRule Λ T) (p : Decorated Λ T) : Decorated Λ T :=
  (switchBox (M (fun e => (p.1 e).1) p.2) p.1,p.2)

theorem switchDecorated_involutive (M : MaskRule Λ T) :
    Function.Involutive (switchDecorated M) := by
  rintro ⟨u,w⟩
  exact Prod.ext (switchBox_involutive (M (fun e => (u e).1) w) u) rfl

theorem JoinMask.mass_or (β : ℝ) {h : T ⊆ Λ} {x y : ↥Λ} {u : BoxTape Λ}
    {w : ↥T → SitePair} {M : BoxMask Λ} (hm : JoinMask h x y u w M) (hxy : x ≠ y)
    (hall : ∀ z : ↥Λ, z ≠ x → z ≠ y → z.val ∈ T) (hu : HasFlux u 0 0) (hw : BoxFits h u w) :
    decoratedMass β Λ T h 0 0 (u,w) =
        decoratedMass β Λ T h (dipole x y) (dipole x y) (switchBox M u,w) ∨
    decoratedMass β Λ T h 0 0 (u,w) =
        decoratedMass β Λ T h (dipole y x) (dipole y x) (switchBox M u,w) := by
  rcases hm.dipole_or hxy hall hw with hp | hn
  · exact Or.inl (decoratedMass_switchBox β hu hw hm.1 hm.2.1 (congrFun hp))
  · exact Or.inr (decoratedMass_switchBox β hu hw hm.1 hm.2.1 (congrFun hn))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
