module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Field.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent

/-! Choose a single input exponent and a common output decay for every homogeneous order contributing to one coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field

open Finset Reference
open Meet.Reading (Hilbert Sample positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open Update.Power (Form extract extract_sum weight)
open scoped Classical

open MeasureTheory NonGaussian
open Update.Ring (input Step Physical)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η δ D : ℝ} {m n k : ℕ}

def levels (n k : ℕ) := max k ((range (n+1)).sup (fun d => input d (2*k)))

theorem level_le (n k : ℕ) : k ≤ levels n k := le_max_left ..

theorem bounds (h : Physical ν η) (m n k : ℕ) (hk : 2 ≤ k)
    (hδ : 0 < δ) {V : ℝ} (hV : 0 < V) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {p z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hp : ∀ S x, 0 < entries p S x) (_hz : ∀ S x, 0 < entries z S x)
        {H : Layers A}, Step ν hc p z η → Decays p (levels n k) δ V H →
          ∀ d ≤ n, Decays z (2*k) c C (Update.Field.raw hc hp d H) := by
  choose c hc C hC hb using fun d => Update.Field.result h m d (2*k) (by omega) hδ hV
  let I := range (n+1)
  have hI : I.Nonempty := ⟨n,mem_range.mpr (Nat.lt_succ_self n)⟩
  obtain ⟨a,_,ha⟩ := exists_min_image I c hI
  obtain ⟨b,_,hb'⟩ := exists_max_image I C hI
  refine ⟨
    c a,hc a,C b,hC b,?_⟩
  intro A _ _ _ _ p z K hi hp hz H hs hH d hd
  have hh : d ∈ I := mem_range.mpr (Nat.lt_succ_of_le hd)
  have hm := le_sup (f := fun j => input j (2*k)) hh
  exact (hb d hi hp hz hs (hH.mono (hm.trans (le_max_right ..)) le_rfl le_rfl)).mono
    le_rfl (ha d hh) (hb' d hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field
end
