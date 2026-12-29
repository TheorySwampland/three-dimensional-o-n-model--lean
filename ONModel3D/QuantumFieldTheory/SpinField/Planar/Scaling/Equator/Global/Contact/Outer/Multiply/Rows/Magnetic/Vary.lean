module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Magnetic.Vary.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance

/-! The vacuum vector of a varying diagonal reading is its magnetic limit
whenever the coupled square error tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows

open Critical Filter MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time Scaling.Equator.Loop.Time.Light
open NonGaussian (betaChi)
open Recovery.Plane (Realization face_le project)
open Recovery.Plane.Embedding (insert pull lattice lattice_limit realVector j j_realize physical_apply)
open Recovery.Strong.Mesh (field)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Plane (Bit)
open scoped Topology

local notation "Pattern" => UniqueCFT.Entropy.Pattern

set_option maxHeartbeats 1600000 in
/-- The vacuum vector of a varying reading is the canonical physical magnetic vector. -/
theorem varying_physical {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hV : (V : Filter Index) ≤ mesh U)
    (D : ℕ → Finset Bit) (f : ∀ p : Index, Pattern (D p.1) → ℝ) (hb : ∀ p w, |f p w| ≤ 1)
    {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hlimit : Tendsto (fun p => ∫ ξ, (f p (Entry.observe (D p.1) (π p.1 ξ)) - x (g ξ))^2 ∂ρ) V
      (𝓝 0)) :
    (varying D f hb).read V (Ultra.vector V Wave.state) =
      Recovery.Plane.Embedding.physical r hν hS ha hlim hμ hU hV (realVector x hx) := by
  let v := realVector x hx
  let y (p : Index) := (varyingReading D f hb p).lattice ν
  let L := lattice r v
  let X := pull r.field v.val
  let Y (p : Index) := insert (r.mesh p.1) face_le (y p)
  have hX : ⇑X =ᵐ[ρ] fun ξ => (x (g ξ) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ r.field).trans (r.field.quasiMeasurePreserving.ae_eq_comp
      (Complex.ofRealCLM.coeFn_compLp' x))
  have hY (p : Index) : ⇑(Y p) =ᵐ[ρ] fun ξ => (f p (Entry.observe (D p.1) (π p.1 ξ)) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ (r.mesh p.1)).trans
      ((r.mesh p.1).quasiMeasurePreserving.ae_eq_comp ((varyingReading D f hb p).lattice_ae ν))
  have hdist : Tendsto (fun p => dist (Y p) X ^ 2) V (𝓝 0) :=
    hlimit.congr fun p => (Recovery.Plane.Embedding.Local.cost (hY p) hX).symm
  have hdist₀ : Tendsto (fun p => dist (Y p) X) V (𝓝 0) := by
    simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using hdist.sqrt
  have hlat : Tendsto (fun p : Index => insert (r.mesh p.1) face_le (L.val p.1))
      V (𝓝 X) := (lattice_limit r hν hS ha hlim hμ v).comp ((first hV).mono_right hU)
  have hlat₀ := tendsto_iff_dist_tendsto_zero.mp hlat
  have hlatdist : Tendsto (fun p => ‖y p - L.val p.1‖) V (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) (by simpa using hdist₀.add hlat₀)
    rw [← dist_eq_norm,← (insert (r.mesh p.1) face_le).dist_map]
    exact (dist_triangle (Y p) X (insert (r.mesh p.1) face_le (L.val p.1))).trans_eq
      (congrArg (dist (Y p) X + ·) (dist_comm X (insert (r.mesh p.1) face_le (L.val p.1))))
  have hpush : Tendsto (fun p => ‖(varyingPush D f hb ν).val p - (Light.Plane.push ν L).val p‖)
      V (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hlatdist
    change ‖Light.Plane.restrict ν p (y p) - Light.Plane.restrict ν p (L.val p.1)‖ ≤ _
    rw [← map_sub]
    exact ((Light.Plane.restrict ν p).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Light.Plane.restrict_bound ν p))

  let B := varyingPush D f hb ν
  let C := Light.Plane.push ν L
  have hBC : Ultra.vector V B = Ultra.vector V C := by
    have herror : Tendsto (fun p => ‖(B - C).val p‖) V (𝓝 0) := hpush
    have hz := tendsto_nhds_unique (Ultra.norm_vector V (B-C)) herror
    exact sub_eq_zero.mp ((map_sub (Ultra.vector V) B C) ▸ norm_eq_zero.mp hz)
  calc
    _ = Ultra.vector V (varyingWave D f hb) := varying_wave D f hb V
    _ = Ultra.vector V B := (varying_push_wave D f hb ν hν hV).symm
    _ = Ultra.vector V C := hBC
    _ = _ := (physical_apply r hν hS ha hlim hμ hU hV v).symm

/-- Arbitrarily varying bounded real coefficients identify the exact magnetic vacuum vector
on the full light ultrafilter. -/
theorem varying_realize {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun n => field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hlim : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hV : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (D : ℕ → Finset Bit) (f : ∀ p : Index, Pattern (D p.1) → ℝ) (hb : ∀ p w, |f p w| ≤ 1)
    {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hlimit : Tendsto (fun p => ∫ ξ, (f p (Entry.observe (D p.1) (π p.1 ξ)) - x (g ξ))^2 ∂ρ) V
      (𝓝 0)) :
    (varying D f hb).read V (Ultra.vector V Wave.state) =
      Light.Plane.realize hν hV (ht.mono_left hU)
        (Multiply.magneticPoint (j r hν hS ha hlim hμ hU hV ht he) x) := by
  have hv : project μ (Kosaki.complexVector x) = realVector x hx :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (realVector x hx).property)
  exact (varying_physical r hν hS ha hlim hμ hU hV D f hb hx hlimit).trans
    ((j_realize r hν hS ha hlim hμ hU hV ht he _).symm.trans (congrArg
      (fun v => Light.Plane.realize hν hV (ht.mono_left hU)
        (j r hν hS ha hlim hμ hU hV ht he v)) hv.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Rows
end
