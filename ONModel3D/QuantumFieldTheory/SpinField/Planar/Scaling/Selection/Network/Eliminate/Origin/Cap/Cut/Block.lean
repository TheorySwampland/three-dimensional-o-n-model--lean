module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Rough.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound

/-! Each band term has vanishing squared size under free laws of the
lattice exterior, uniformly in the choice of such law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed
open QFTInfra.Foundation
open Stress.Multiple.Expansion.Window (Block)
open Stress.Fixed.Gap.Report (Outside)
open Equator.Rigid (Measured axialUnit axialUnit_limit Growth normalizedLaw normalizedKernel)
open Point.Trim (sample sample_continuous)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {a : ℕ → Spacing} {r : ℕ → ℕ} {R₀ R : ℝ}

private theorem band_term_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hlim : HasFieldLimit atTop (fun i => law ν S (axialUnit hν) (a i)) (normalizedLaw Q))
    (hm : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q))
    (hgap : ∀ᶠ i in atTop, 16 * ((a i).val * (r i : ℝ)) < R)
    {b : Block} (hb : b.compact) (hout : ∀ j x, x ∈ tsupport ⇑(b.f j) → R < radius x)
    {s : Finset (Fin b.n)} (hs : s.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ q, (Outside q (r i) ∨ q = ν) →
      (∫ σ, sample S (axialUnit hν) (a i) (term n b s) σ ^ 2 ∂q.toMeasure) ≤ δ := by
  obtain ⟨j₀, hj₀⟩ := hs
  choose g hg hbg using fun j => Point.Trim.envelope (b.f j) (hb j)
  have hg₀ (j : Fin b.n) (x : Point 2) : 0 ≤ g j x := (abs_nonneg _).trans (hbg j x)
  let e (n : ℕ) (j : Fin b.n) := if j ∈ s then band n (g j) else g j
  let G := Fin.append g g
  let F (n : ℕ) := Fin.append (e n) (e n)
  have he (n : ℕ) (j : Fin b.n) : HasCompactSupport ⇑(e n j) := by
    by_cases hj : j ∈ s
    · simpa only [e, ite_eq_left hj] using band_compact n (hg j)
    · simpa only [e, ite_eq_right hj] using hg j
  have he_le (n : ℕ) (j : Fin b.n) (x : Point 2) : |e n j x| ≤ |g j x| := by
    rw [abs_of_nonneg (hg₀ j x)]
    by_cases hj : j ∈ s
    · simp only [e, ite_eq_left hj, abs_of_nonneg (band_nonneg n (hg j) (hg₀ j) x)]
      exact band_le n (hg j) (hg₀ j) x
    · simp only [e, ite_eq_right hj, abs_of_nonneg (hg₀ j x)]
      exact le_rfl
  have hG (j : Fin (b.n + b.n)) : HasCompactSupport ⇑(G j) := by
    cases j using Fin.addCases with
    | left j => simpa only [G, Fin.append_left] using hg j
    | right j => simpa only [G, Fin.append_right] using hg j
  have hF (n : ℕ) (j : Fin (b.n + b.n)) : HasCompactSupport ⇑(F n j) := by
    cases j using Fin.addCases with
    | left j => simpa only [F, Fin.append_left] using he n j
    | right j => simpa only [F, Fin.append_right] using he n j
  have hFg (n : ℕ) (j : Fin (b.n + b.n)) (x : Point 2) : |F n j x| ≤ |G j x| := by
    cases j using Fin.addCases with
    | left j => simpa only [F, G, Fin.append_left] using he_le n j x
    | right j => simpa only [F, G, Fin.append_right] using he_le n j x
  have hz (x : Point 2) (hx : x 0 ≠ 0) : ∀ᶠ n in atTop, F n (Fin.castAdd b.n j₀) x = 0 := by
    filter_upwards [keep_eventually_one hx] with n hn
    simp only [F, Fin.append_left, e, ite_eq_left hj₀, band_apply (hg j₀), hn, sub_self, zero_mul]
  have hzero := mixed_moment_zero hm (fun _ : Fin (b.n+b.n) => 0) hG F hF hFg _ hz
  filter_upwards [hzero.eventually_lt_const hδ] with n hn
  let B := term n b s
  let d := B.join B
  have hB : B.compact := term_compact n hb s
  have hd : d.compact := Block.compact_join hB hB
  have hleft (k : Fin b.n) : d.f (Fin.castAdd b.n k) = B.f k :=
    Fin.append_left (m := b.n) (n := b.n) B.f B.f k
  have hright (k : Fin b.n) : d.f (Fin.natAdd b.n k) = B.f k :=
    Fin.append_right (m := b.n) (n := b.n) B.f B.f k
  have hBo (j : Fin B.n) (x : Point 2) (hx : x ∈ tsupport ⇑(B.f j)) : R < radius x :=
    hout j x (term_support n hb s j hx)
  have hdo (j : Fin d.n) (x : Point 2) (hx : x ∈ tsupport ⇑(d.f j)) : R < radius x := by
    change Fin (b.n+b.n) at j
    refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_) j hx
    · exact hBo k x (Eq.mp (congrArg (fun f : RealTest => x ∈ tsupport ⇑f) (hleft k)) hk)
    · exact hBo k x (Eq.mp (congrArg (fun f : RealTest => x ∈ tsupport ⇑f) (hright k)) hk)
  have hBe (j : Fin b.n) (x : Point 2) : |B.f j x| ≤ e n j x := by
    by_cases hj : j ∈ s
    · simpa only [B, term, e, ite_eq_left hj] using abs_band_le n (hb j) (hg j) (hbg j) x
    · simpa only [B, term, e, ite_eq_right hj] using abs_trim_le n (hb j) (hbg j) x
  have hde (j : Fin d.n) (x : Point 2) : |d.f j x| ≤ F n j x := by
    change Fin (b.n+b.n) at j
    cases j using Fin.addCases with
    | left j =>
      refine Eq.mpr (congrArg (fun f : RealTest => |f x| ≤ F n (Fin.castAdd b.n j) x) (hleft j)) ?_
      simpa only [F, Fin.append_left] using hBe j x
    | right j =>
      refine Eq.mpr (congrArg (fun f : RealTest => |f x| ≤ F n (Fin.natAdd b.n j) x) (hright j)) ?_
      simpa only [F, Fin.append_right] using hBe j x
  have ht := (hlim.2 (b.n+b.n) (fun j => componentTest (N := 2) 0 (F n j))).2.2
  filter_upwards [hgap, ht.eventually_lt_const hn] with i hi hh q hq
  have hc := Cap.comparison hν hS hq (axialUnit hν) hi d hd hdo (hF n) hde
  have heq (σ : Ω) : sample S (axialUnit hν) (a i) d σ =
      sample S (axialUnit hν) (a i) B σ ^ 2 := by
    simp only [d, sample, Block.value_join, pow_two]
  simp only [heq] at hc
  exact hc.trans hh.le

/-- Integrate a finite sum of observables with uniform squared bounds. -/
theorem l2_sum_le (q : ProbabilityMeasure Ω) {ι : Type} (s : Finset ι)
    (f : ι → Observable) (hf : ∀ j, IsBoundedObservable (f j))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hh : ∀ j ∈ s, (∫ σ, f j σ ^ 2 ∂q.toMeasure) ≤ (ε / ((s.card : ℝ) + 1)) ^ 2) :
    Cube.l2 q.toMeasure (fun σ => ∑ j ∈ s, f j σ) ≤ ε := by
  have hsq (j) : Integrable (fun σ => f j σ ^ 2) q.toMeasure := by
    simpa only [Pi.mul_apply, pow_two] using ((hf j).mul (hf j)).integrable q
  have hsum : Integrable (fun σ => (∑ j ∈ s, f j σ) ^ 2) q.toMeasure := by
    have hi := IsBoundedObservable.finsetSum f hf s
    simpa only [Pi.mul_apply, pow_two, Finset.sum_apply] using (hi.mul hi).integrable q
  unfold Cube.l2
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hε)
  have hN : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have hnp : 0 < (s.card : ℝ) + 1 := by positivity
  have hle : (s.card : ℝ) * (ε / ((s.card : ℝ) + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hnp]
    nlinarith only [hε]
  calc
    _ ≤ ∫ σ, (s.card : ℝ) * ∑ j ∈ s, f j σ ^ 2 ∂q.toMeasure :=
      integral_mono hsum ((integrable_finsetSum s (fun j _ => hsq j)).const_mul _)
        (fun σ => sq_sum_le_card_mul_sum_sq)
    _ = (s.card : ℝ) * ∑ j ∈ s, ∫ σ, f j σ ^ 2 ∂q.toMeasure := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => hsq j)]
    _ ≤ (s.card : ℝ) * ∑ _ ∈ s, (ε / ((s.card : ℝ) + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hh) hN
    _ = ((s.card : ℝ) * (ε / ((s.card : ℝ) + 1))) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_pow, pow_two (s.card : ℝ), mul_assoc]
    _ ≤ ε ^ 2 := pow_le_pow_left₀ (mul_nonneg hN (div_nonneg hε hnp.le)) hle 2

/-- The cutoff error of one magnetic block is small in all exterior
free laws and the full free law, for every sufficiently fine mesh. -/
theorem block (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hr : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R₀))
    (hgap : 16 * R₀ < R) (b : Block) (hb : b.compact)
    (hout : ∀ j x, x ∈ tsupport ⇑(b.f j) → R < radius x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ q, (Outside q (r i) ∨ q = ν) →
      Cube.l2 q.toMeasure (fun σ => sample S (axialUnit hν) (a i) b σ -
        sample S (axialUnit hν) (a i) (b.map (trim n)) σ) ≤ ε := by
  obtain ⟨_, hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hQ : Q ∈ clusterLaws ν S p := ⟨a, ha, hl⟩
  have hlim := axialUnit_limit hν hS hp ha hl (hg.unit hν hS hp hQ)
  have hm := hg.normalized_moments hν hS hp hQ (hw.primary hν hS hp hQ).2.1
  let T := (Finset.univ : Finset (Fin b.n)).powerset.erase ∅
  have hgap' := (hr.const_mul (16 : ℝ)).eventually_lt_const hgap
  have hd : 0 < (ε / ((T.card : ℝ) + 1)) ^ 2 := by positivity
  have hsmall (s) (hs : s ∈ T) := band_term_small hν hS hlim hm hgap' hb hout
    (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hs).1) hd
  filter_upwards [(eventually_all_finset T).mpr hsmall] with n hn
  filter_upwards [(eventually_all_finset T).mpr hn] with i hi q hq
  simp only [sample, value_sub]
  exact l2_sum_le q T (fun s => sample S (axialUnit hν) (a i) (term n b s))
    (fun s => .of_continuous (sample_continuous hS _ (term_compact n hb s)))
    hε.le (fun s hs => hi s hs q hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut
