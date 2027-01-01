module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Screen

/-! Exponential layer bounds for the full-cell variation follow by telescoping consecutive radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table)
open Actual.Update
open Actual.Update.Ring
open Real (exp)

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {η δ D : ℝ} {A : Type} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {q z : Letters A}
    {m : ℕ} {K : Channel (width m) A}

def increment (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H V : Layers A) : Layers A :=
  Actual.Update.Field.increment fun N => mixed hc hq N d H V

def forward (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (z : Letters A) (d : ℕ) (H V : Layers A) : Layers A :=
  Chain.Scale.Report.Gain.Carrier.Tier.zeroMean z (increment hc hq d H V)

theorem tail (h : Screen ν η) (m d k : ℕ) (hk : 0 < k) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x), (∀ S x, 0 < entries z S x) →
      ∀ {H V : Layers A}, Step ν hc q z η → Decays q (input d k) δ D H →
      Decays q (input d k) δ D V → Decays z k c C (increment hc hq d H V) := by
  obtain ⟨ρ,hρ,hacc⟩ := h m d k hk δ hδ D
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hacc.and (eventually_ge_atTop 1))
  let w (N : ℕ) := rough m d N D*((box m).card*(((N+1:ℕ):ℝ)*D))
  have hw (j : ℕ) : 0 ≤ w j := mul_nonneg (rough_nonneg _ _ _ hD) (by positivity)
  obtain ⟨C,hC,hb⟩ := Actual.Update.Field.decay hρ R hw
  refine ⟨ρ/2,by positivity,C,hC,?_⟩
  intro A _ _ _ _ q z K hc hq hz H V hs hf hv
  refine hb (H := fun N => mixed hc hq N d H V) hk ?_ ?_
  · intro N
    rw [← moment_iff hz hk]
    exact vary_price hc hq hz hs.homogeneous hs.push hk hδ hD hf
      (central_price hq hs.homogeneous (by positivity : 0 < 2^(d+1)*k) hδ
        (hv.mono (input_le d k) le_rfl le_rfl) m N)
  intro j hj
  have ha := (hR j hj).1 hc hq hz hs hf hv
  have he := (hR j hj).2
  exact (moment_iff hz hk _).mp (ha (j+1) (Nat.le_succ _) (by omega))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
