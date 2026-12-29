module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Read
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Factor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Approximate

/-! The magnetic multiplier is determined by mean-square convergence
along the same ultrafilter used to form the physical embedding. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm

open Critical Scaling Strong Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Contact.Outer.Multiply
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Recovery.Plane.Embedding (j j_realize realVector physical)
open Hole (Reading)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}

private theorem product_limit {F : Filter ℕ} {P Q : ℕ → Ξ → ℝ} {p q : Ξ → ℝ}
    (hp : Tendsto (fun n => ∫ ξ, (P n ξ - p ξ)^2 ∂ρ) F (𝓝 0))
    (hq : Tendsto (fun n => ∫ ξ, (Q n ξ - q ξ)^2 ∂ρ) F (𝓝 0))
    (hP : ∀ n, MemLp (P n) 2 ρ) (hQ : ∀ n, MemLp (Q n) 2 ρ)
    (hp' : MemLp p 2 ρ) (hq' : MemLp q 2 ρ)
    (hPb : ∀ n ξ, |P n ξ| ≤ 1) (hqb : ∀ᵐ ξ ∂ρ, |q ξ| ≤ 1) :
    Tendsto (fun n => ∫ ξ, (P n ξ * Q n ξ - p ξ * q ξ)^2 ∂ρ) F (𝓝 0) := by
  have ht := (hq.add hp).const_mul (2 : ℝ)
  rw [add_zero, mul_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) ht
  have h₁ : Integrable (fun ξ => (Q n ξ - q ξ)^2) ρ := ((hQ n).sub hq').integrable_sq
  have h₂ : Integrable (fun ξ => (P n ξ - p ξ)^2) ρ := ((hP n).sub hp').integrable_sq
  rw [← integral_add h₁ h₂, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((h₁.add h₂).const_mul _) (hqb.mono fun ξ hξ => by
      simpa only [one_pow, one_mul] using Block.Union.Extend.error (hPb n ξ) hξ)

variable [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)

theorem Action.represented_along (b : ℕ → Reading) (x : space μ) {X : Field 2 → ℝ}
    (hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ))
    (hb : Tendsto (fun n => ∫ ξ, ((b n).value (π n ξ) - X (G ξ))^2 ∂ρ) U (𝓝 0)) :
    Light.Ultra.vector V (Reading.waveSeq b) = physical r hν hS ha hl hn hu hv x := by
  have hd := Recovery.Plane.Embedding.Local.distance r hν hS ha hl hn hu hv b x hx
  have hz := tendsto_nhds_unique hd hb
  exact dist_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz)

variable {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (b : ℕ → Reading) (H : Field 2 → ℝ) (hH : Measurable[zeroRecord] H)
    (hb : ∀ ω, |H ω| ≤ 1)
    (hlim : Tendsto (fun n => ∫ ξ, ((b n).value (π n ξ) - H (G ξ))^2 ∂ρ) U (𝓝 0))

local notation "J" => j r hν hS ha hl hn hu hv ht he
local notation "realize" => Light.Plane.realize hν hv (ht.mono_left hu)
local notation "M" => Sheet.multiplier μ H hH hb

include hlim in
private theorem action_unit_along (h : Lp ℝ 2 μ.toMeasure)
    (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hbound : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1) :
    Magnetic.op V b (realize (J (realVector h hh))) = realize (J (M (realVector h hh))) := by
  let x := realVector h hh
  have hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (h ω : ℂ) := Complex.ofRealCLM.coeFn_compLp' h
  obtain ⟨c, hc⟩ := Action.reading r hν hS ha hl hn h hh hbound
  have hcx := Action.represented_along r hν hS ha hl hn hu hv c x hx (hc.limit.mono_left hu)
  have hm : ⇑(M x).val =ᵐ[μ.toMeasure] fun ω => ((H ω * h ω : ℝ) : ℂ) := by
    rw [Sheet.multiplier_apply]
    filter_upwards [Sheet.mul_ae μ.toMeasure H (hH.mono zeroRecord_le le_rfl) hb x.val, hx]
      with ω h₁ h₂
    rw [h₁, h₂, Complex.ofReal_mul]
  have hbLp (n : ℕ) : MemLp (fun ξ => (b n).value (π n ξ)) 2 ρ :=
    MemLp.of_bound ((Hole.Approximate.measurable_value (b n)).comp
      (r.mesh n).measurable).aestronglyMeasurable 1
      (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le ((b n).le_one _))
  have hHLp : MemLp (H ∘ G) 2 ρ :=
    MemLp.of_bound ((hH.mono zeroRecord_le le_rfl).comp r.field.measurable).aestronglyMeasurable
      1 (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le (hb (G ξ)))
  let d (n : ℕ) := Magnetic.multiply (b n) (c n)
  have hprod := product_limit hlim (hc.limit.mono_left hu) hbLp hc.varying hHLp hc.fixed
    (fun n _ => (b n).le_one _) (r.field.quasiMeasurePreserving.ae hbound)
  have hlimit : Tendsto (fun n => ∫ ξ, ((d n).value (π n ξ) - H (G ξ) * h (G ξ))^2 ∂ρ)
      U (𝓝 0) := by
    simpa only [d, Magnetic.value_multiply, Function.comp_apply] using hprod
  have hdy := Action.represented_along r hν hS ha hl hn hu hv d (M x) hm hlimit
  calc
    _ = Magnetic.op V b (Light.Ultra.vector V (Reading.waveSeq c)) := by
      rw [hcx, j_realize]
    _ = Light.Ultra.vector V (Reading.waveSeq d) := by
      rw [← Reading.multiplier_state c V]
      change (Magnetic.op V b * Magnetic.op V c) (Light.Ultra.vector V Light.Wave.state) = _
      rw [← Magnetic.op_multiply]
      exact Reading.multiplier_state d V
    _ = _ := by rw [hdy, j_realize]

include hlim in
/-- The realized magnetic embedding intertwines the finite reading
operator with multiplication whenever the error vanishes along the
physical ultrafilter. -/
theorem action_along (x : space μ) :
    Magnetic.op V b (realize (J x)) = realize (J (M x)) := by
  let L := ((realize).comp J).toContinuousLinearMap
  exact Action.ext_unit ((Magnetic.op V b).comp L) (L.comp M)
    (action_unit_along r hν hS ha hl hn hu hv ht he b H hH hb hlim) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm
end
