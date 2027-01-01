module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Closed

/-! The bounded Borel tests form a closed subspace. All coefficients
of an exterior jet therefore act on normal measures by integration,
including after inserting one measure in a product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Network Network.Flow Filter MvPowerSeries
open Slot (Mass point pairing)
open Initial (Tested product_tested)
open Magnetic.Germ (specialize formal)
open scoped Topology

variable {κ ι : Type} {F : Network.Flow.Frame κ} {q u : ℝ} {k n M : ℕ} {η : Wide}

def tests (F : Network.Flow.Frame κ) (q : ℝ) : Submodule ℝ (Mass F q →L[ℝ] ℝ) where
  carrier := {f | Tested f}
  zero_mem' := Tested.zero
  add_mem' := fun {a b} ha hb => Tested.add (f := a) (g := b) ha hb
  smul_mem' := fun r a ha => Tested.mul (f := a) ha r

theorem tests_closed (F : Network.Flow.Frame κ) (q : ℝ) : IsClosed (tests F q : Set (Mass F q →L[ℝ] ℝ)) :=
  Tested.closed (Ω := Slot.Local F q)

theorem points (F : Network.Flow.Frame κ) (q : ℝ) (η : Wide) : Separates (tests F q) (point η) := by
  intro a ha he
  have ht : Tested a := ha
  exact ContinuousLinearMap.ext (fun M => congrFun (ht.ext_point η Tested.zero he) M)

structure Chart (η : Wide) (P : Probes n F q) (R : Family → Jet ℂ n) : Prop where
  normal : ∀ O j, P O j ∈ tests F q
  point_eq : ∀ O (w : Slot.Local F q), testAt (P O) (point η w) = R (join O w.val)

def printed [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ}
    (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n) (η : Wide) (o : F.Tables)
    (y : (ι → ℝ) → Table.Map F.Tone) (w : Family) :=
  specialize ψ (formal (fun z => value F.cost F.period_pos (F.put o η.width (y z)) η.width w))

theorem chart [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (hA : 1 ≤ F.protect) (hq : q < 1/2) (η : Wide) (o : F.Tables)
    {y : (ι → ℝ) → Table.Map F.Tone} (hy : AnalyticAt ℝ y 0) :
    Chart η (exteriorRead hn ψ hA hq η o y) (printed ψ η o y) := by
  have ha (O : Family) := (Slot.pairing_analytic hA hq η O o _).comp hy
  constructor
  · exact fun O => expand_mem hn ψ (tests_closed F q) (ha O) (.of_forall fun _ =>
      show Tested _ from ⟨Slot.readAt hA hq η O o _,fun _ => rfl⟩)
  intro O w
  rw [exteriorRead,test_expand hn ψ (ha O),printed]
  simp only [Function.comp_apply,Slot.pairing_point]

theorem rows {P : Probes n F u} {R : Family → Jet ℂ n} (h : Chart η P R)
    (O : Family) (L : Placement.Layout F q u k) (hA : 1 ≤ F.protect) (hq : q < 1/2) :
    Rows (tests F q) (testAt (P O) ∘ L.product η hA hq) := by
  intro y i f
  obtain ⟨a,ha,he⟩ := normal_test (h.normal O) f
  obtain ⟨B,hB⟩ := (show Tested a from ha)
  obtain ⟨T,hT⟩ := product_tested L η hA hq y i B
  exact ⟨(N.eval (Slot.Local F q)).flip T,show Tested _ from ⟨T,fun _ => rfl⟩,
    fun x => (he _).trans ((hB _).trans (hT x))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
