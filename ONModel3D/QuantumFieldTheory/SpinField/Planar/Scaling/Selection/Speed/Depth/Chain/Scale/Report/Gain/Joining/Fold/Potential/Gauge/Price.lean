module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Physical

/-! Take consecutive differences of the partial response to obtain exponentially decaying layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical


open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Actual.Update.Ring
open Real (exp)
local notation "Ω" => SpinConfiguration 2


namespace Gauge

open Actual.Update
open Actual.Ancestor.Marginal.Trim (stem stem_cut bud_read)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Layer.Band.Tree (grouped)
local notation "τ" => StatisticalMechanics.move
variable {A U : Type} {m N s d k : ℕ} {u : Site} {P : Precision}
    {δ D c C ρ : ℝ} {ν : ProbabilityMeasure Ω}

def primitive [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H : Layers A) (i : ↥(box m)) (V : Layers A) :=
  Actual.Update.Field.increment (sample hc hq d H i V)

theorem price (hν : IsFreeBoundaryState betaChi ν)
    (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) (hD : 0 < D) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x), (∀ S x, 0 < entries z S x) →
      ∀ {H V : Layers A}, Step ν hc q z (display hν).choose →
      Decays q (input d k) δ D H → Decays q (input d k) δ D V →
      ∀ i : ↥(box m), Decays z k c C (primitive hc hq d H i V) := by
  obtain ⟨ρ,hρ,ha⟩ := physical hν m d k hk hd D
  obtain ⟨R,hR⟩ := eventually_atTop.1 ha
  let w (s : ℕ) := rough m d s D*(((s+1:ℕ):ℝ)*D)
  have hw (s : ℕ) : 0 ≤ w s := mul_nonneg (rough_nonneg _ _ _ hD) (by positivity)
  obtain ⟨C,hC,hb⟩ := Actual.Update.Field.decay hρ R hw
  refine ⟨ρ/2,by positivity,C,hC,?_⟩
  intro A _ _ _ _ q z K hc hq hz H V hs hf hv i
  refine hb (H := sample hc hq d H i V) hk ?_ ?_
  · intro s
    rw [← moment_iff hz hk]
    refine vary_price hc hq hz hs.homogeneous hs.push hk hd hD hf (F := stem {i} V s) ?_
    unfold stem
    simp only [sum_singleton]
    exact ((table_crop hq hs.homogeneous (move_inside i.property (child_room m s))).moment _).mpr
      (partial_price hq (by positivity : 0 < 2^(d+1)*k) hd (hv.mono (input_le d k) le_rfl le_rfl) s)
  intro j hj
  exact (moment_iff hz hk _).mp (hR j hj hc hq hz hs hf hv i).1

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
