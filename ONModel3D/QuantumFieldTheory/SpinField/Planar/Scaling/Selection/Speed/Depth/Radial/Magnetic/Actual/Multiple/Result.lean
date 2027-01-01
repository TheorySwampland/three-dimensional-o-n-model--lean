module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Height
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same large lattice multiple works at every row of the
visit and for every unit direction of the measured series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Translate (place)
open Offset (gain gain_later gain_mono sections length sections_top sections_move sections_iff)
open Window (evaluate)
open Word.Arm (Sampling)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {S L : ℕ → ℕ} {Z : ℕ → Letters A}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {b B D k n N M s : ℕ} {δ : ℝ} {v : Site}
    {F : ℕ → Row (Test.tests A) X}

open Window
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (layers)
open Asymptotics

variable {m K : ℕ} {H : Channel K A} {u : Letters A} {κ : ℝ} {D₀ : Detector A X}
    {p : ℕ → ℤ → Letters A} {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    (h : Linked l w m H u κ D₀ p (layers Z))

variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι] {b₀ : Module.Basis ι ℝ X}
    {e : Letter.Pattern A → MvPowerSeries ι ℝ}
local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D₀.pull H)


open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Critical
open Selection.Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Offset (Space)
variable {Q₀ : FieldLaw 2} {Δ κ' : ℝ} {hκ : 0 < κ'} {m₀ : ℕ} {V : Model Q₀ Δ m₀ A}
    {r : Route A (Word A m₀)} {f : ℕ → Update.Layers A}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem result (ha : Ray.Aligned g (layers Z) b₀ D₀ e G)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hl : l ≤ g)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D₀) R)
    (hx : Label.Exact l (Weight.actual w J) t R)
    (hp : PositiveScale l a) (ho : window a =O[l] fun s => (Weight.actual w J s:ℝ))
    (hu : Space V g w Z D₀ hκ r f S G J) :
    Lattice.Samples l a (Weight.actual w J) ((Test.tests A).cylinders.words t R) := by
  have hm : 0 < m₀ ∧ ∀ s, Homogeneous (Z s) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,h₀,_,_,_,_,hm,_⟩ := hu
    exact ⟨hm,h₀⟩
  have hb : 2 ≤ width m₀ := by unfold width; have := hm.1; omega
  have hz : Ray.priced g Z G := by simpa only [layers,move,add_zero,Int.toNat_natCast] using ha.priced
  have h₁ := anchor hu hw hJ hl hp ho
  intro k p B M _
  obtain ⟨C,hC,hready⟩ := uniform h₁ hw hJ hl hp hz (directions X) k (max B p)
    (low B) (precision M)
  refine ⟨B+2*width m₀*C,Nat.le_add_right ..,?_⟩
  filter_upwards [height hp hb hC,hready,response h hp hr hx k B M,hp.large]
    with s hheight hready he hs i hi hj hk
  let H' := (width m₀)^(C*length a s)
  refine ⟨H',hheight.1,hheight.2,?_⟩
  intro x hx n hn F hF e he' j hj'
  have hn' : n ≤ limit (max B p) (length a s) := le_limit.mpr (hn.trans
    (Real.exp_le_exp.mpr (mul_le_mul (Nat.cast_le.mpr (le_max_left ..))
      (Nat.le_ceil _) (zero_le_one.trans hs) (Nat.cast_nonneg _))))
  have hv := Critical.Cut.box_subset (le_max_right B p) (site he' hj')
  obtain ⟨hu,h₀,hf⟩ := hready i n hn' _ hv
  have hd := he i hi hj hk _ (hf F hF)
  rw [Nat.mul_comm j H',mul_smul,word h hu h₀ s k i x F (hm.2 _)]
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hx))).trans hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
