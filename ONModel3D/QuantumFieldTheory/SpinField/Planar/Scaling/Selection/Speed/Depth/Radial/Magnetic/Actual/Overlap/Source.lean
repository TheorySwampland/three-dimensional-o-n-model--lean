module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Pair
import Mathlib.Tactic.Positivity

/-! Each centered nonlinear source preserves the translation
relation, with constants fixed before choosing the two inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Real (exp)
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {hh : Homogeneous q} {m s n a N k d : ℕ} {δ D b M : ℝ}
    {H V : Layers A}
open Actual.Update
open Actual.Update.Ring
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Reading.Orbit.Insertion (Degree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Filter NonGaussian
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {η ρ c C : ℝ}
variable [Nonempty A] {z : Letters A} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {hz : ∀ S x, 0 < entries z S x}
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Transport (summed_hasSum)
open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub zeroMean_sum)
open scoped Topology

omit [Nonempty A] in
theorem raw_eq (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H : Layers A) :
    Field.raw hc hq d H = ((d:ℝ)+1)⁻¹ • Potential.increment hc hq d H H := by
  rw [Potential.increment,← map_smul]
  rfl

theorem source (h : Stable ν η) (hp : Potential.Screen ν η)
    (hg : Potential.Gauge ν η) (m d k : ℕ) (hk : 1 ≤ k) :
    ∃ I ≥ (2:ℕ), ∀ δ > (0:ℝ), ∀ b > (0:ℝ), ∃ e > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      (hh : Homogeneous z) {V H : Layers A} (hs : Step ν hc q z η),
      Decays q I δ 1 V → Decays q I δ 1 H → ∀ U > (0:ℝ),
      Shifts hs.homogeneous I b U (summed q V - summed q H) →
      Motion hh (2*k) e (C*U) (Field.source hc hq z d V) (Field.source hc hq z d H) := by
  obtain ⟨I,hI,hI'⟩ := diagonal h hp hg m d (2*k) (by omega)
  refine ⟨I + input d 2,by omega,?_⟩
  intro δ hδ b hb
  obtain ⟨e,he,C,hC,ht⟩ := hI' δ hδ b hb
  obtain ⟨c,hc',B,_,hv⟩ := Potential.tail hp m d 2 (by decide) hδ zero_lt_one
  let r := ((d:ℝ)+1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  refine ⟨e,he,|r| * C,by positivity,?_⟩
  intro A _ _ _ _ q z K hc hq hz hh V H hs hV hH U hU hZ
  have h₁ := ht hc hq hz hh hs (hV.mono (Nat.le_add_right ..) le_rfl le_rfl)
    (hH.mono (Nat.le_add_right ..) le_rfl le_rfl) U hU (hZ.mono (Nat.le_add_right ..) le_rfl le_rfl)
  have hu {W : Layers A} (hW : Decays q (I + input d 2) δ 1 W) :
      Decays z 2 c (|r| * B) (Field.raw hc hq d W) := by
    have hw := hW.mono (Nat.le_add_left (input d 2) I) le_rfl le_rfl
    rw [raw_eq]
    exact (hv hc hq hz hs hw hw).scale r
  refine centered hk he hc' (hu hV) (hu hH) ?_
  rw [raw_eq,raw_eq,summed_scale,summed_scale,← smul_sub,mul_assoc]
  exact Residual.shift_scale h₁ r

def stage (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (z : Letters A) (d : ℕ) (V : Layers A) : Layers A :=
  ∑ i ∈ range d, Field.source hc hq z (i+1) V

theorem stages (h : Stable ν η) (hp : Potential.Screen ν η)
    (hg : Potential.Gauge ν η) (m d k : ℕ) (hk : 1 ≤ k) :
    ∃ I ≥ (2:ℕ), ∀ δ > (0:ℝ), ∀ b > (0:ℝ), ∃ e > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      (hh : Homogeneous z) {V H : Layers A} (hs : Step ν hc q z η),
      Decays q I δ 1 V → Decays q I δ 1 H → ∀ U > (0:ℝ),
      Shifts hs.homogeneous I b U (summed q V - summed q H) →
      Motion hh (2*k) e (C*U) (stage hc hq z d V) (stage hc hq z d H) := by
  induction d with
  | zero =>
    refine ⟨2,le_rfl,fun _ _ _ _ => ⟨1,one_pos,1,one_pos,?_⟩⟩
    intro A _ _ _ _ q z K hc hq hz hh V H hs _ _ U hU _
    simp only [stage,range_zero,sum_empty]
    exact Motion.zero hh (by omega) 1 (by positivity)
  | succ d ih =>
    obtain ⟨I,hI,hI'⟩ := ih
    obtain ⟨J,_,hJ'⟩ := source h hp hg m (d+1) k hk
    refine ⟨I+J,by omega,?_⟩
    intro δ hδ b hb
    obtain ⟨e,he,C,hC,ht⟩ := hI' δ hδ b hb
    obtain ⟨f,hf,D,hD,hu⟩ := hJ' δ hδ b hb
    refine ⟨min e f,lt_min he hf,C+D,by positivity,?_⟩
    intro A _ _ _ _ q z K hc hq hz hh V H hs hV hH U hU hZ
    have h₁ := ht hc hq hz hh hs (hV.mono (Nat.le_add_right ..) le_rfl le_rfl)
      (hH.mono (Nat.le_add_right ..) le_rfl le_rfl) U hU (hZ.mono (Nat.le_add_right ..) le_rfl le_rfl)
    have h₂ := hu hc hq hz hh hs (hV.mono (Nat.le_add_left ..) le_rfl le_rfl)
      (hH.mono (Nat.le_add_left ..) le_rfl le_rfl) U hU (hZ.mono (Nat.le_add_left ..) le_rfl le_rfl)
    rw [stage,stage,sum_range_succ,sum_range_succ,add_mul]
    exact h₁.add h₂ hk he hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
