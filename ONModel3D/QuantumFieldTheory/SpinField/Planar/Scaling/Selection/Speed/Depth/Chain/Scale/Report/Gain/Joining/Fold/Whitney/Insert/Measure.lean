module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Depth

/-! Recover the unnormalized insertion from a genuinely bounded product and one scalar, uniformly in the measured box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Lag (sites core product)
open Lag.Panel (localWords field)
open Actual.Ancestor.Insert (pair)
open Meet.Resolvent (Sequence)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    (mark : Fin 2 → A → ℝ) (u : List Signal.Mark)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

open Actual.Ancestor Meet
open Meet.Reading (project)
open Potential.Posterior (crop)

local notation "G₀" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "W₀" => fun t => localWords (Meet.Reading.Sample.law ((Q₀) t)) (G₀ t)

open Lag.Panel (scaled panel_scalar product_bound)
open Actual.Ancestor.Advance (panel_read)
open Actual.Ancestor.Shift.Scale (radius)
open Finset
variable {σ : Type*} {l : Filter σ} {t j : σ → ℕ} {M b : ℕ}
    {δ : ℕ → X} {L : σ → List Signal.Mark}

def amount (d : Directions p B) (mark : Fin 2 → A → ℝ)
    (t j : ℕ) (u : List Signal.Mark) (i : I) :=
  Arm.represent (raw d mark u t j i)

theorem measured_sum (z : ℝ) (k : ℕ) :
    ∀ᶠ t in g, ∀ u : List Signal.Mark, ∀ {j n : ℕ} (hn : n ≤ S t) (hj : j^2 ≤ n)
      (hi : sites j u ⊆ box n) (i : I) (x : X),
      (amount d (scaled z mark) t j u i).partialSum (k+1) x =
      z^u.length * ∑ b ∈ range (k+1),
        coeff b (pair (panel_read hκ p.lower p.F t x (p.R t) hn)
          (product j u mark ∘ project hi)
          (crop hj (Cell.value hκ p.lower (d.columnAt (B i)) t x (p.R t) (j^2)))) := by
  filter_upwards [measured d (scaled z mark) k] with t ht u j n hn hj hi i x
  rw [FormalMultilinearSeries.partialSum,Finset.mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [amount,(graded _ _ _ _ _ _).diagonal,ht u hn hj hi i x b (mem_range_succ_iff.mp hb)]
  have he : product j u (scaled z mark) ∘ project hi =
      fun y => z ^ u.length * (product j u mark ∘ project hi) y :=
    funext fun _ => Lag.Panel.scaled_product z mark u j _
  rw [he,panel_scalar (p := p),coeff_C_mul]

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [MeasurableSpace A] in
theorem factor_mark (mark : Fin 2 → A → ℝ) :
    ∃ z ≥ (1:ℝ), ∃ a : Fin 2 → A → ℝ, (∀ i x, |a i x| ≤ 1) ∧ mark = scaled z a := by
  obtain ⟨M,hM,h⟩ := Expense.marker_bound mark
  have hp := zero_lt_one.trans_le hM
  refine ⟨M,hM,(fun i x => mark i x / M),fun i x => ?_,?_⟩
  · rw [abs_div,abs_of_pos hp]
    exact (div_le_one hp).mpr (h i x)
  funext i x
  exact (mul_div_cancel₀ (mark i x) hp.ne').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
