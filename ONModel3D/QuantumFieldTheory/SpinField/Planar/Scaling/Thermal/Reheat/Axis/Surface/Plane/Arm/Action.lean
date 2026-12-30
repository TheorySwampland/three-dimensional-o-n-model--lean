module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Digit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Along

/-! Intertwining the diagonal reading on the finite layers with
multiplication on the magnetic image. Equality for bounded real
records suffices by density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm

open Critical Filter MeasureTheory
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Length (Band)
open Recovery.Plane (space vacuum)
open Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}

open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Recovery.Plane.Embedding (realVector)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong
open StatisticalMechanics.PhaseDiagram
open Recovery.Plane

variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {β : ℕ → Band}
    {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (hu : (U : Filter ℕ) ≤ atTop)
    {hv : (V : Filter Index) ≤ mesh U} {ht : Tendsto t U atTop}
    {J : space μ →ₗᵢ[ℂ] Hilbert β hv ht}
    (l : Link ρ β μ π G hv ht J)
    (b : ℕ → Reading) (H : Field 2 → ℝ) (hH : Measurable[zeroRecord] H)
    (hb : ∀ ω, |H ω| ≤ 1)
    (hlim : Tendsto (fun n => ∫ ξ, ((b n).value (π n ξ) - H (G ξ))^2 ∂ρ) U (𝓝 0))

local notation "P" => realize β hv ht
local notation "M" => Sheet.multiplier μ H hH hb

include r hS hβ hu l

include hlim in
private theorem action_unit_along (h : Lp ℝ 2 μ.toMeasure)
    (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hbound : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1) :
    Magnetic.op V b (P (J (realVector h hh))) = P (J (M (realVector h hh))) := by
  let x := realVector h hh
  have hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (h ω : ℂ) := Complex.ofRealCLM.coeFn_compLp' h
  obtain ⟨c, hc⟩ := Opening.reading r hS hβ h hh hbound
  have hcx := l.represented_along c x hx (hc.limit.mono_left hu)
  have hm : ⇑(M x).val =ᵐ[μ.toMeasure] fun ω => ((H ω * h ω : ℝ) : ℂ) := by
    rw [Sheet.multiplier_apply]
    filter_upwards [Sheet.mul_ae μ.toMeasure H (hH.mono zeroRecord_le le_rfl) hb x.val, hx]
      with ω h₁ h₂
    rw [h₁, h₂, Complex.ofReal_mul]
  have hbLp (n : ℕ) : MemLp (fun ξ => (b n).value (π n ξ)) 2 ρ :=
    MemLp.of_bound ((Equator.Rigid.Special.Axis.Probe.measurable_value (b n)).comp
      (r.mesh n).measurable).aestronglyMeasurable 1
      (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le ((b n).le_one _))
  have hHLp : MemLp (H ∘ G) 2 ρ :=
    MemLp.of_bound ((hH.mono zeroRecord_le le_rfl).comp r.field.measurable).aestronglyMeasurable
      1 (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le (hb (G ξ)))
  let d (n : ℕ) := Magnetic.multiply (b n) (c n)
  have hprod := Recovery.Plane.Arm.product_limit hlim (hc.limit.mono_left hu) hbLp hc.varying hHLp hc.fixed
    (fun n _ => (b n).le_one _) (r.field.quasiMeasurePreserving.ae hbound)
  have hlimit : Tendsto (fun n => ∫ ξ, ((d n).value (π n ξ) - H (G ξ) * h (G ξ))^2 ∂ρ)
      U (𝓝 0) := by
    simpa only [d, Magnetic.value_multiply, Function.comp_apply] using hprod
  have hdy := l.represented_along d (M x) hm hlimit
  calc
    _ = Magnetic.op V b (Magnetic.op V c (Ultra.vector V (state β))) := by rw [hcx]
    _ = Magnetic.op V d (Ultra.vector V (state β)) := by
      change (Magnetic.op V b * Magnetic.op V c) _ = _
      rw [← Magnetic.op_multiply]
    _ = _ := hdy

include hlim in
theorem action_along (x : space μ) :
    Magnetic.op V b (P (J x)) = P (J (M x)) := by
  let L := ((P).comp J).toContinuousLinearMap
  exact Recovery.Plane.Arm.Action.ext_unit ((Magnetic.op V b).comp L) (L.comp M)
    (action_unit_along r hS hβ hu l b H hH hb hlim) x

theorem action (hstrong : Square ρ (fun n ξ => (b n).value (π n ξ)) (H ∘ G))
    (x : space μ) : Magnetic.op V b (P (J x)) = P (J (M x)) :=
  action_along r hS hβ hu l b H hH hb (hstrong.limit.mono_left hu) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm
end
