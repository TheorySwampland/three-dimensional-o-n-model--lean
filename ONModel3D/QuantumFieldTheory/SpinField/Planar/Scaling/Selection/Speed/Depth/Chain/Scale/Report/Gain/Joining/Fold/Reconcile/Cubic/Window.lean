module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Common.Response

/-! The physical coordinate curve preserves the whole odd cube through every
degree up to a prescribed order, uniformly over the moving depth interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Filter Finset Reference Actual
open Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open PowerSeries WordJet
open Recovery.Letter.Restart.Symmetry (Group3 digit site)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects)
open Actual.Ancestor Actual.Ancestor.Coordinate
open scoped Topology Classical
open Meet.Weight (actual)
open Chain.Scale.Report (layers)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Word.Probe (window_eq)

def Whole {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (β : Group3 →* Equiv.Perm A) (U : ℤ → Expansion ℕ A X) (s j n k : ℕ) : Prop :=
  ∀ a : Group3, ∀ d ≤ k, ∀ x : X, ∀ f : Reverse.Test A n,
    coeff d (Coordinate.reading (U (-(j:ℤ))) s x (f ∘ carryWord β a n)) =
      coeff d (Coordinate.reading (U (-(j:ℤ))) s x f)

structure Retained {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (l : Filter ℕ) (T : ℕ → ℕ) (β : Group3 →* Equiv.Perm A) (U : ℤ → Expansion ℕ A X) : Prop where
  consistent : ∀ s i, TreeJet.Consistent U s i
  whole : ∀ k B : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc 1 (T s), Whole β U s j (Probe.size B j) k

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {ι : Type} [Fintype ι]
    {m N q₀ : ℕ} {K : Channel (width m) A} {D : Detector A X}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {l g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {T R₀ S : ℕ → ℕ}
    {κ κ' r : ℝ} {p : ℕ → ℤ → Letters A} {u : Letters A}
    {b : Module.Basis ι ℝ X} {e : Letter.Pattern A → MvPowerSeries ι ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Mixing.Interior K} {hκ : 0 < κ'}
    {hN : D.sites ⊆ box N} {a : ∀ n, Word.Arm.Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ'}
    {hh : ∀ s i, Homogeneous (q s i)} {hs : ∀ s, N ≤ S s}
    {Y : Jet.Fields X q} {F : Jet.Laws A X S} {W : Jet.Solvers q S X}
    (h : Linked l w q₀ K u κ D p (layers Z))

local notation "Q" => Test.samples h.lower h.source.floor
local notation "t₀" => Row.base Q (Row.rows w J (measured_rows (Jet.row R₀ F))) (D.pull K)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem retained (ha : Ray.Aligned g (layers Z) b D e (Jet.row R₀ F))
    (hw : Horizon.Wide g l w J (Word.Probe.scale T) R₀ S)
    (ht : ∀ᶠ s in l, T s ≤ actual w J s)
    (hr : Compare.Response l (actual w J) t₀ (Test.tests A).mass
      ((Test.tests A).cylinders.operator D) R)
    (hx : Label.Exact l (actual w J) t₀ R)
    (hj : Jet.Series g R₀ β hc hκ hq hh D hN hs a W r Y F)
    (hK : Respects β K) (hz : ∀ᶠ s in g, ∀ i ≤ 2*R₀ s, Symmetric β (q s i))
    (hm : ∀ᶠ s in g, q s (R₀ s) = layers Z s 0) :
    Retained l T β ((Test.tests A).cylinders.words t₀ R) := by
  refine ⟨TreeJet.consistent (Test.tests A) t₀ R,?_⟩
  intro k B
  have hf : ∀ᶠ s in g, ∀ d ∈ range k, ∀ x, ∀ i ≤ 2*R₀ s, Parity.Fixed β (F s x d i) :=
    (eventually_all_finset (range k)).mpr (fun d _ => Parity.rows hj hK hz d)
  have hphys := Coordinate.physical h ha hw.positive hw.common hw.sub hr hx hw.active
  have hcenter := Coordinate.middle hw.positive hw.common hw.sub hm hw.active 1
  filter_upwards [ht,(eventually_all_finset (range (k+1))).mpr (fun d _ => hphys d 1),
    hcenter,hw.move_eventually (hz.and hf) 1,
    hw.bounded_fit (Shift.Scale.bounded_radius hw.active B) 1]
    with s hs hlink hM hmove hfit j hj v d hd x f
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  let i : ℤ := -(j:ℤ)
  have hi : (i.natAbs:ℝ) ≤ (1:ℕ)*Meet.window (Word.Probe.scale T) s := by
    rw [window_eq,Nat.cast_one,one_mul]
    exact (Nat.cast_le.mpr (show i.natAbs ≤ T s by unfold i; omega)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hi₁ : i.natAbs ≤ actual w J s := by unfold i; omega
  have hi₂ : (i+1).natAbs ≤ actual w J s := by unfold i; omega
  have hl : Probe.size B j ≤ Shift.Scale.radius (Word.Probe.scale T) B s := by
    unfold Shift.Scale.radius Probe.size
    rw [window_eq]
    exact Nat.ceil_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr h₂).trans (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg _)))
  have hn := hl.trans (hfit i hi)
  obtain ⟨hbase,hrow⟩ := hmove i hi
  have hmid : R₀ (move i s) ≤ 2*R₀ (move i s) := by omega
  have hsym := hbase _ hmid
  rw [hM i hi hi₁] at hsym
  exact Parity.transferred (a := v) (positive (h.source.floor s i) h.lower) hsym
    (fun c hc z => hrow c (mem_range.mpr (hc.trans_le hd)) z _ hmid) hn
    (fun y => hlink d (mem_range_succ_iff.mpr hd) i hi hi₁ hi₂ hn y x) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
