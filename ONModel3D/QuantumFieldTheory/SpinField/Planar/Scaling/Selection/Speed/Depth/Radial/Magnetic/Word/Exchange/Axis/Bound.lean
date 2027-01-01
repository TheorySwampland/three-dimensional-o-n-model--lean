module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Mixed

/-! Evaluate the measured pair with the two actual reference masses. The finer distance determines both point forecasts. -/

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

set_option maxHeartbeats 2200000 in
theorem measured_bound (hc : Meet.Mixing.Interior K)
    (hcost : Cube.Cost ν H) (hH : 1 ≤ H) (hB : 1 ≤ B) (hc₀ : 0 < c)
    (hs : 3*(H*B)^2*exp (-c*j) ≤ 1/16)
    (hg : 8 ≤ g) (hζ : 0 < ζ)
    (h₀ : 4 ≤ thickness 4 j) (h₁ : 4 ≤ thickness 4 (j+1))
    (he : Q = (one P m (Meet.Terminal.rule hc)).output)
    (hQ : Exchange.Reads ν ψ e ξ τ β Q q) (hP : Exchange.Reads ν ψ e ξ τ β P p)
    (hw : Expense.Record K g j w) (hw' : Expense.Record K g (j+1) w')
    (hm : Magnet.Menu hν K Q g j w B γ c) (hm' : Magnet.Menu hν K P g (j+1) w' B γ c)
    (i : Index w) (i' : Index w') (hl : width m*(w.get i).2.1 ≤ (w'.get i').2.1)
    (hu : (w'.get i').2.1 < width m*((w.get i).2.1+1))
    (hF : Measured P ν F)
    (ha : coeff 0 u = (√(money j w q i))⁻¹) (ha' : coeff 0 u' = (√(money (j+1) w' p i'))⁻¹)
    (hx : ‖x‖ ≤ 2*(width m:ℝ)) (hz : x ∈ Z)
    (ht : Entry.support K (0,{axis (w.get i).2.1}) ⊆ Z) (b : Fin 2) :
    |coeff 0 (paired F (Expense.pointKernel (A × Tag.Bits) ⟨x,hz⟩) (Entry.sample K _ ht)
      (fun z => C (ζ*Tag.mark b z)*u') (fun z => C (ζ*Tag.mark b (z
        ⟨axis (w.get i).2.1,mem_singleton_self _⟩))*u)) - 1| ≤ 1/16 := by
  obtain ⟨hd,hn,h₁'⟩ := clearance hw hg h₀ i (combine m L)
  obtain ⟨hd',hr,h₂'⟩ := clearance hw' hg h₁ i' L
  obtain ⟨a,heq,ha₁,ha₂⟩ := mesh (by omega : 0 < (w'.get i').2.1) hl hu L
  have h₃ := hm i a ha₂
  have h₄ := hm' i' a ha₁
  rw [hQ.draw] at h₃
  rw [hP.draw] at h₄
  dsimp only at ha ha'
  rw [mass_scale] at ha ha'
  rw [physical hc hP.repeated hQ.repeated he hF hd hζ ha ha' hx hz ht b]
  exact mixed hcost hH hB hc₀ hs hx hl hu heq hn hr h₁' h₂' h₃ h₄ b
    (hP.admissible.1.vector.continuous b) (hP.admissible.1.vector.support b)
    (hQ.admissible.1.vector.continuous b) (hQ.admissible.1.vector.support b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis
end
