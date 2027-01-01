module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.CenterLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Latent.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Action

/-! Transfer the symmetry of the signed rows through the same coordinate curve, then restrict the full box to any finite cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity

open Filter Finset Reference
open Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open PowerSeries WordJet
open Recovery.Letter.Restart.Symmetry (Group3 digit site)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects)
open Ancestor Ancestor.Coordinate
open scoped Topology Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {n N k s : ℕ}
    {U : ℤ → Expansion ℕ A X} {i : ℤ} {x : X}

omit [Fintype A] in
theorem local_action (β : Group3 →* Equiv.Perm A) {a : Group3} (ha : a.1 = 1) (n : ℕ) (y : Recovery.Letter.Word A n) :
    carryWord β a n y = β a ∘ y := by
  funext v
  change β a (y ((digit a.1 n).symm v)) =
    β a (y v)
  refine congrArg (fun z => β a (y z)) (Subtype.ext ?_)
  change (site a.1).symm v.val = v.val
  rw [ha,map_one]
  rfl

theorem restrict (hr : Word.Latent.Consistent U) {S : Finset Site} (h : S ⊆ box n)
    {a : Group3} (ha : a.1 = 1) (he : ∀ f : Reverse.Test A n,
      coeff k (Coordinate.reading (U i) s x (f ∘ carryWord β a n)) = coeff k (Coordinate.reading (U i) s x f))
    (w : ↥S → A) :
    U i S (β a ∘ w) s k (fun _ => x) = U i S w s k (fun _ => x) := by
  let φ (z : ↥S → A) : Reverse.Test A n := Pi.single z 1 ∘ project h
  have hz (z : ↥S → A) : coeff k (Coordinate.reading (U i) s x (φ z)) = U i S z s k (fun _ => x) := by
    rw [Coordinate.reading,coeff_mk]
    unfold φ
    simp only [Function.comp_apply]
    rw [← hr s i k x h (Pi.single z 1),sum_eq_single_of_mem z (mem_univ _),Pi.single_eq_same,one_mul]
    intro y _ hy
    rw [Pi.single_eq_of_ne hy,zero_mul]
  have hv : φ (β a ∘ w) ∘ carryWord β a n = φ w := by
    funext y
    rw [Function.comp_apply,local_action β ha]
    change (Pi.single (β a ∘ w) 1 : (↥S → A) → ℝ) (β a ∘ project h y) =
      (Pi.single w 1 : (↥S → A) → ℝ) (project h y)
    by_cases hz : project h y = w
    · rw [hz,Pi.single_eq_same,Pi.single_eq_same]
    have hm : β a ∘ project h y ≠ β a ∘ w :=
      fun e => hz (funext (fun v => (β a).injective (congrFun e v)))
    rw [Pi.single_eq_of_ne hm,Pi.single_eq_of_ne hz]
  rw [← hz (β a ∘ w),← hz w,← he (φ (β a ∘ w)),hv]

variable [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {q : Letters A} {G : ℕ → X → Reverse.Row A N}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem panel_turn (hq : ∀ S y, 0 < entries q S y) (hs : Symmetric β q)
    (hr : ∀ d < k, ∀ y, Fixed β (G d y))
    (hn : n ≤ N) (f : Reverse.Test A n) (x : X) {a : Group3} {j : ℕ} (hj : j ≤ k) :
    coeff j (panel hq G hn (f ∘ carryWord β a n) x) =
      coeff j (panel hq G hn f x) := by
  cases j with
  | zero =>
    rw [panel,panel,Advance.weighted_zero,Advance.weighted_zero]
    simp only [coeff_zero_eq_constantCoeff_apply,constantCoeff_C]
    exact average hs hq N a (Reverse.lift hn f)
  | succ j =>
    rw [panel,panel,Advance.weighted_real,Advance.weighted_real]
    exact hr j hj x a (Reverse.lift hn f)

set_option maxHeartbeats 1500000 in
theorem transferred {a : Group3} (hq : ∀ S y, 0 < entries q S y) (hs : Symmetric β q)
    (hr : ∀ d < k, ∀ y, Fixed β (G d y))
    (hn : n ≤ N) {v : ℝ → X}
    (hc : ∀ f : Reverse.Test A n, Marginal.Grade.linked k
      (Coordinate.reading (U i) s x f, fun t => panel hq G hn f (v t))) (f : Reverse.Test A n) :
    coeff k (Coordinate.reading (U i) s x (f ∘ carryWord β a n)) = coeff k (Coordinate.reading (U i) s x f) := by
  refine (hc (f ∘ carryWord β a n)).coefficient.trans (Eq.trans ?_ (hc f).coefficient.symm)
  refine sum_congr rfl fun j hj => congrArg (Update.Power.extract _ _) (funext fun t => ?_)
  exact panel_turn (a := a) hq hs hr hn f (v t) (mem_range_succ_iff.mp hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity
end
