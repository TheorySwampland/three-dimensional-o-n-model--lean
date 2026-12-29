module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cross.Bound

/-! A bounded time-zero reading acts on the embedded magnetic space
by multiplication by its strong limit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm

open Critical Scaling Strong Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Contact.Outer.Multiply
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Recovery.Plane.Embedding (j j_realize realVector physical)
open Separation.Transfer (Square)
open Hole (Reading)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (b : ℕ → Reading) (H : Field 2 → ℝ)
    (hH : Measurable[zeroRecord] H) (hb : ∀ ω, |H ω| ≤ 1)
    (hstrong : Square ρ (fun n ξ => (b n).value (π n ξ)) (H ∘ G))

local notation "J" => j r hν hS ha hl hn hu hv ht he
local notation "realize" => Light.Plane.realize hν hv (ht.mono_left hu)
local notation "M" => Sheet.multiplier μ H hH hb

include hstrong in
private theorem action_unit (h : Lp ℝ 2 μ.toMeasure)
    (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hbound : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1) :
    Magnetic.op V b (realize (J (realVector h hh))) = realize (J (M (realVector h hh))) := by
  let x := realVector h hh
  have hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (h ω : ℂ) := Complex.ofRealCLM.coeFn_compLp' h
  obtain ⟨c, hc⟩ := Action.reading r hν hS ha hl hn h hh hbound
  have hcx := Action.represented r hν hS ha hl hn hu hv c x hx hc.limit
  have hm : ⇑(M x).val =ᵐ[μ.toMeasure] fun ω => ((H ω * h ω : ℝ) : ℂ) := by
    rw [Sheet.multiplier_apply]
    filter_upwards [Sheet.mul_ae μ.toMeasure H (hH.mono zeroRecord_le le_rfl) hb x.val, hx]
      with ω h₁ h₂
    rw [h₁, h₂, Complex.ofReal_mul]
  let d (n : ℕ) := Magnetic.multiply (b n) (c n)
  have hprod := Cross.multiply hstrong hc
    (fun n => .of_forall fun ξ => (b n).le_one _) (r.field.quasiMeasurePreserving.ae hbound)
  have hlimit : Tendsto (fun n => ∫ ξ, ((d n).value (π n ξ) - H (G ξ) * h (G ξ))^2 ∂ρ)
      atTop (𝓝 0) := by
    simpa only [d, Magnetic.value_multiply, Function.comp_apply,
      Block.Union.Extend.Match] using hprod
  have hdy := Action.represented r hν hS ha hl hn hu hv d (M x) hm hlimit
  calc
    _ = Magnetic.op V b (Light.Ultra.vector V (Reading.waveSeq c)) := by
      rw [hcx, j_realize]
    _ = Light.Ultra.vector V (Reading.waveSeq d) := by
      rw [← Reading.multiplier_state c V]
      change (Magnetic.op V b * Magnetic.op V c) (Light.Ultra.vector V Light.Wave.state) = _
      rw [← Magnetic.op_multiply]
      exact Reading.multiplier_state d V
    _ = _ := by rw [hdy, j_realize]

include hstrong in
/-- The lattice time-zero multiplier intertwines the realized magnetic
embedding with multiplication by the limiting field reading. -/
theorem action (x : space μ) :
    Magnetic.op V b (realize (J x)) = realize (J (M x)) := by
  let L := ((realize).comp J).toContinuousLinearMap
  exact Action.ext_unit ((Magnetic.op V b).comp L) (L.comp M)
    (action_unit r hν hS ha hl hn hu hv ht he b H hH hb hstrong) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm
end
