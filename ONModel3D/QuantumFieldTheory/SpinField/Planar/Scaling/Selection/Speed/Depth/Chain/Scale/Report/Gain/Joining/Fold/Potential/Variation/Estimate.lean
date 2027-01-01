module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Layers
import Mathlib.Tactic.Positivity

/-! Control the interpolation nodes and the marked increment with one uniform exponential bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Filter Finset MeasureTheory NonGaussian Reference
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean decays_sub)
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open Actual.Update.Power (extract weight center)
open Actual.Update.Ring (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η e D c C : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k : ℕ} {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {H V : Layers A}

theorem node (hk : 0 < k) (hD : 0 < D) (hH : Decays q k e D H)
    (hV : Decays q k e D V) {i n : ℕ} (hi : i ∈ range (n+1)) :
    Decays q k e (D+(n:ℝ)*D) (H+(i:ℝ) • V) := by
  have hh := decays_sub hk hH (hV.scale (-(i:ℝ)))
  rw [neg_smul,sub_neg_eq_add,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  exact hh.mono le_rfl le_rfl
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Nat.le_of_lt_succ (mem_range.mp hi))) hD.le) _)

theorem estimate (hp : Update.Ring.Physical ν η) (hs : Screen ν η) (m d k : ℕ)
    (hk : 0 < k) (he : 0 < e) (hD : 0 < D) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x), (∀ S x, 0 < entries z S x) →
      ∀ {H V : Layers A}, Step ν hc q z η →
      Decays q (Update.Ring.input (d+1) k) e D H →
      Decays q (Update.Ring.input (d+1) k) e D V →
      Decays z k c C (uncentered hc hq d H V) := by
  obtain ⟨a,ha,B,hB,hb⟩ := Update.Field.result hp m (d+1) k hk he
    (by positivity : 0 < D+((d+2:ℕ):ℝ)*D)
  obtain ⟨b,hb',E,hE,hv⟩ := tail hs m (d+1) k hk he hD
  let I (i : ℕ) := |Update.Power.weight (d+2) 1 i| * B
  have hI (i : ℕ) : 0 ≤ I i := mul_nonneg (abs_nonneg _) hB.le
  refine ⟨min a b,lt_min ha hb',(∑ i ∈ range (d+2+1), I i) + E,?_,?_⟩
  · exact add_pos_of_nonneg_of_pos (sum_nonneg (fun i _ => hI i)) hE
  intro A _ _ _ _ q z K hc hq hz H V hstep hH hV
  have hl (i : ℕ) (hi : i ∈ range (d+2+1)) :
      Decays z k a (I i) (Update.Power.weight (d+2) 1 i • Update.Field.raw hc hq (d+1) (H+(i:ℝ) • V)) :=
    (hb hc hq hz hstep (node (Update.Ring.input_pos _ hk) hD hH hV hi)).scale _
  exact decays_sub hk ((Decays.sum hl hk).mono le_rfl (min_le_left _ _) le_rfl)
    ((hv hc hq hz hstep hH hV).mono le_rfl (min_le_right _ _) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
