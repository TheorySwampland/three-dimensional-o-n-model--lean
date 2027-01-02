module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity

/-! Keep the test amplitude linear when restoring an arbitrary energy and perturbation from unit bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far

open Finset Reference UniqueCFT.Report
open Actual.Update
open Actual.Update.Ring
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Reading.Orbit.Insertion (Degree)
open Real (exp)
open scoped Classical

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open PowerSeries (coeff)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Filter NonGaussian MeasureTheory

variable {A U : Type} {m N n r d s k : ℕ} {P : Precision} {δ D c C ρ : ℝ}
    {H : Layers A} {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}

open Potential.Posterior (norm_scale norm_sum)
open Actual.Reverse (normAt)
open Potential.Variation (connected response_scale)
open Actual.Update.Power (extensive)
open Meet.Correction (response_smul)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

def delta (N d : ℕ) (E B F : Word A (combine N m) → ℝ) :=
  row hc hq N d (E+B) F - row hc hq N d E F

omit [Nonempty A] in
theorem row_scale (N d : ℕ) (E F : Word A (combine N m) → ℝ) (r t : ℝ) :
    row hc hq N d (r • E) (t • F) = (r^d*t) • row hc hq N d E F := by
  funext u
  rw [row,response_smul,response_scale,map_smul,PowerSeries.coeff_rescale,Pi.smul_apply,row]
  simp only [smul_eq_mul]
  ring

omit [Nonempty A] in
theorem delta_scale (N d : ℕ) (E B F : Word A (combine N m) → ℝ) (r t : ℝ) :
    delta hc hq N d (r • E) (r • B) (t • F) = (r^d*t) • delta hc hq N d E B F := by
  rw [delta,← smul_add,row_scale,row_scale,← smul_sub,delta]

theorem scalar_wide (B₀ : ℕ) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
        {H : Layers A} {D E : ℝ},
        Step ν hc q z (display hν).choose → 0 < D → 0 < E → Decays q (input d k) δ D H →
        ∀ {N n : ℕ}, s ≤ N → N ≤ B₀*s → ∀ hn : n ≤ N, n ≤ Actual.Update.Ring.start d s →
        ∀ {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}, Away m N s G →
        normAt q (input d k) G ≤ D → normAt q (input d k) f ≤ E →
        normAt z k (delta hc hq N d (energy H (combine N m)) G
          (f ∘ extract (hn.trans (le_combine ..)))) ≤ D^d*E*exp (-(ρ*s)) := by
  obtain ⟨ρ,hρ,h⟩ := physical_wide B₀ hν m d k hk hd 1
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [h] with s hs A _ _ _ _ p q K hc hp hq H D E ht hD hE hH N n hl hN hn hr G f hg hG hf
  have hi := input_pos d hk
  have ha : Decays p (input d k) δ 1 (D⁻¹ • H) := by
    simpa only [abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using hH.scale D⁻¹
  have hb : Away m N s (D⁻¹ • G) :=
    fun x y e => congrArg (D⁻¹ • ·) (hg x y e)
  have hw := hs hc hp hq ht ha hl hN hn hr hb
    ((moment_iff hp hi _).mpr (by
      rw [norm_scale p hi,abs_of_pos (inv_pos.mpr hD),inv_mul_le_iff₀ hD,mul_one]
      exact hG))
    ((moment_iff hp hi (E⁻¹ • f)).mpr (by
      rw [norm_scale p hi,abs_of_pos (inv_pos.mpr hE),inv_mul_le_iff₀ hE,mul_one]
      exact hf))
  let e := energy H (combine N m)
  let F := f ∘ extract (hn.trans (le_combine N m))
  have hw' : normAt q k (delta hc hp N d (D⁻¹ • e) (D⁻¹ • G) (E⁻¹ • F)) ≤ exp (-(ρ*s)) := by
    have he : energy (D⁻¹ • H) (combine N m) = D⁻¹ • e :=
      map_smul (extensive A (combine N m)) _ _
    rw [he] at hw
    exact (moment_iff hq hk _).mp hw
  have hv := mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ D^d*E)
  rwa [← abs_of_pos (by positivity : 0 < D^d*E),← norm_scale q hk,← delta_scale,
    smul_inv_smul₀ hD.ne',smul_inv_smul₀ hD.ne',smul_inv_smul₀ hE.ne',
    abs_of_pos (by positivity : 0 < D^d*E)] at hv

theorem scalar {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
        {H : Layers A} {D E : ℝ},
        Step ν hc q z (display hν).choose → 0 < D → 0 < E → Decays q (input d k) δ D H →
        ∀ {N n : ℕ}, s ≤ N → N ≤ 16*s → ∀ hn : n ≤ N, n ≤ Actual.Update.Ring.start d s →
        ∀ {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}, Away m N s G →
        normAt q (input d k) G ≤ D → normAt q (input d k) f ≤ E →
        normAt z k (delta hc hq N d (energy H (combine N m)) G
          (f ∘ extract (hn.trans (le_combine ..)))) ≤ D^d*E*exp (-(ρ*s)) :=
  scalar_wide 16 hν m d k hk hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
