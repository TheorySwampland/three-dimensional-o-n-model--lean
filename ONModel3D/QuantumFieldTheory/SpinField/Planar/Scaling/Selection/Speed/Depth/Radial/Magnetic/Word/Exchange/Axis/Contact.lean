module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Bound

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Choose a common lower lattice size and depth before both observation words, the direction, the displaced site and its color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis

open Critical Filter Finset Real MeasureTheory NonGaussian WordJet PowerSeries
open TreeJet
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Root.Block (width width_pos center)
open Recovery.Letter
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine width_combine one)
open Chain.Scale.Report.Gain.Carrier (reader)
open UniqueCFT.Report (Law)
open Survey (axis thickness span extentBox Index referenceMass)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {Z : Finset Site} {L m j g D E : ℕ}
    {P : Sensor (A × Tag.Bits) 0 L} {Q : Sensor (A × Tag.Bits) 0 (combine m L)}
    {K : Reference.Channel (width m) (A × Tag.Bits)}
    {F : TreeJet.Model (↥Z → A × Tag.Bits)} {w w' : List Signal.Mark}
    {p q : Reference.Letters (A × Tag.Bits)} {x : Site} {ζ c B H γ : ℝ}
    {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {u u' : Direction}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z
local notation "A₀" => A × Tag.Bits
local notation "V" => reader P
local notation "W" => reader Q

local notation "money" => fun k (w : List Signal.Mark) v i =>
  referenceMass (K := K) (g := g) (H := thickness 4 k) mark w v i

set_option maxHeartbeats 1800000 in
theorem mixed_point (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hf : Magnet.Correct ν ψ e ξ τ) (hm : 1 < width m)
    (hg : 8 ≤ g) (hζ : 0 < ζ) :
    ∃ L₀ ≥ 1, ∀ᶠ j : ℕ in atTop, ∀ L ≥ L₀,
      ∀ {P : Sensor (A × Tag.Bits) 0 L} {Q : Sensor (A × Tag.Bits) 0 (combine m L)},
      Q = (one P m (Meet.Terminal.rule hc)).output →
      ∀ {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {q p : Reference.Letters (A × Tag.Bits)},
      Exchange.Reads ν ψ e ξ τ β Q q → Exchange.Reads ν ψ e ξ τ β P p →
      ∀ {w w' : List Signal.Mark}, Expense.Record K g j w → Expense.Record K g (j+1) w' →
      ∀ (i : Index w) (i' : Index w'), width m*(w.get i).2.1 ≤ (w'.get i').2.1 →
        (w'.get i').2.1 < width m*((w.get i).2.1+1) →
      ∀ {Z : Finset Site} {F : TreeJet.Model (↥Z → A × Tag.Bits)}, Measured P ν F →
      ∀ {u u' : Direction}, coeff 0 u = (√(money j w q i))⁻¹ →
        coeff 0 u' = (√(money (j+1) w' p i'))⁻¹ →
      ∀ x : Site, ‖x‖ ≤ 2*(width m:ℝ) → ∀ (hz : x ∈ Z)
        (ht : Entry.support K (0,{axis (w.get i).2.1}) ⊆ Z) (b : Fin 2),
        |coeff 0 (paired F (Expense.pointKernel (A × Tag.Bits) ⟨x,hz⟩) (Entry.sample K _ ht)
          (fun z => C (ζ*Tag.mark b z)*u') (fun z => C (ζ*Tag.mark b (z
            ⟨axis (w.get i).2.1,mem_singleton_self _⟩))*u)) - 1| ≤ 1/16 := by
  obtain ⟨H,hH,hcost⟩ := Cube.cost hν Current.bounded_twist
  obtain ⟨d,hd,B,hB,c,hc₀,γ,_,h⟩ := Magnet.menu hν Current.bounded_twist hf hm hg 0 K
  have he := tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₀))
  have hp := he.const_mul (3*(H*B)^2)
  rw [mul_zero] at hp
  refine ⟨d,hd,?_⟩
  filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h,
    hp.eventually_le_const (by norm_num : (0:ℝ)<1/16)] with j hj hj' he L hL P Q
    hq β p p' hQ hP w w' hw hw' i i' hl hu Z F hF u u' ha ha' x hx hz ht b
  have hl' : d ≤ combine m L := hL.trans (Nat.le_add_left ..)
  exact measured_bound hc hcost hH hB hc₀ he hg hζ hj.1 hj'.1 hq hQ hP hw hw'
    (hj.2 Q hl' hQ.admissible hw.parcel) (hj'.2 P hL hP.admissible hw'.parcel)
    i i' hl hu hF ha ha' hx hz ht b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis
end
