module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Smear.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Schwarz

/-! The angular smear converges to the Kelvin moment obtained from the
radial vector on the same row and subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window (Block kelvin Valid)
open Uniqueness.Rank.Radial Angular
open Dose.Neutral.Fourier (product)
open Correlation (tick)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2} {J p C M E : ℝ}
  {n m : ℕ} {f : Fin m → RealTest} {φ : ℕ → ℕ} {v : ℕ → Dose.Leg.Magnetic K Δ}

def amplitude (s : Spacing) : Spacing :=
  ⟨Real.sqrt 2 * s.val, mul_pos (Real.sqrt_pos.mpr zero_lt_two) s.property⟩

private theorem smear_read (hS : IsRawField S) (a s : Spacing) (q : Fin m → Bool)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (ν : Bond.State) (X : Observable) :
    pairer ν X (smear a (amplitude s) q f) =
      ∑ l : Spin.Color m, (product q l).re * pairing ν X (sample hS a s (word ⟨m,l,f⟩)) := by
  have he : Response.observable (smear a (amplitude s) q f) =
      ∑ l : Spin.Color m, (product q l).re • sample hS a s (word ⟨m,l,f⟩) := by
    ext σ
    rw [evaluation hS a (amplitude s) q hf, Wall.Read.Word.charge_eq]
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    change (∏ i, (amplitude s).val * S a σ (componentTest (l i) (f i))) =
      ∏ i, Real.sqrt 2 * (s.val * S a σ (componentTest (l i) (f i)))
    simp only [amplitude, mul_assoc]
  rw [pairer_apply, he]
  change linearPair ν X _ = _
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem smear_limit (hS : IsRawField S) (h : Reheat.Realization S b a z Y) (hs : Scales Y Δ)
    (g : Chart μ K Δ) (ha : Aligned L b a u) (hb : ∀ i, (L i).β = (b i).val)
    (ht : Expansion.Trial L G H r u w Δ p C M E n) (hC : 0 < C)
    (hφ : StrictMono φ) (hr : Expansion.Represents g.image (form hS Δ a z L G H r w) φ v)
    (hi : Wedge.Inverse (magneticExtension K) Δ J p (v 0) tick v)
    (hK : Dose.Leg.Geometry K Δ) (j : ℕ) (q : Fin m → Bool) (hf : Valid f) :
    Tendsto (fun i => pairer (L (φ i)).state (source L G H r w (φ i))
      (smear (scaledMesh (beat j) (a (φ i))) (amplitude (scaledUnit Δ (beat j) (z (φ i))))
        q (kelvin (Δ/2) ∘ f))) atTop
      (𝓝 (∫ y, Response.moment (v j) q y * Response.tensor f y)) := by
  rw [moment g.conformal (v j) q hf]
  refine (tendsto_finsetSum _ fun l _ =>
    (exterior_limit hS h hs g ha hb ht hC hφ hr hi hK (exterior Δ l hf) j).const_mul
      (product q l).re).congr fun i => ?_
  exact (smear_read hS (scaledMesh (beat j) (a (φ i))) (scaledUnit Δ (beat j) (z (φ i)))
    q (exterior Δ (fun _ => 0) hf).compact (L (φ i)).state (source L G H r w (φ i))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end
