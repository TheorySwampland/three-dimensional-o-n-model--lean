module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Direction
public import NonzeroQFT.HankelLaplace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Push the lattice reflection inequality through a single realization
of a law. For each reciprocal time step the delay and the step are
rounded separately, so every finite form is a genuine Hankel form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Threshold
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped Topology NNReal

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}

theorem hankel_axial (hν : IsFreeBoundaryState betaChi ν) : HankelPositive (axial ν) := by
  obtain ⟨hr, hs, _⟩ := reflected hν
  have h := axis_hankel hr hs 0 (fun _ : Unit => 0) (fun _ => rfl) (fun _ => 1)
  have he : layerCorrelation ν (Pi.single 0 1) (fun _ : Unit => 0) (fun _ => 1) = axial ν := by
    funext n
    have hu : n • (Pi.single 0 1 : Site) = Pi.single 0 (n : ℤ) := by
      funext i
      by_cases hi : i = 0 <;> simp [hi]
    simp only [layerCorrelation, Fintype.sum_unique, one_mul, hu, sub_self, add_zero]
    rfl
  rwa [he] at h

theorem line_order (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) {r u : ℝ} (hr : 0 < r) (hu : r ≤ u) :
    0 ≤ line μ u ∧ line μ u ≤ line μ r := by
  obtain ⟨n, hn, ht, hl⟩ := Law.reciprocal_cluster hν hS hp hμ
  let m := fun (s : ℝ) (j : ℕ) => ⌊s * (n j : ℝ)⌋₊
  let f := fun (s : ℝ) (j : ℕ) => factor ν S p (n j) (hn j) * axial ν (m s j)
  have ha (s) (hs : 0 < s) : Tendsto (f s) atTop (𝓝 (2 * line μ s)) :=
    tendsto_axial hν hS hp hn ht hl hs
      ((tendsto_nat_floor_mul_div_atTop hs.le).comp (tendsto_natCast_atTop_atTop.comp ht))
  have he (j) : m r j ≤ m u j :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))
  have h₀ := ge_of_tendsto (ha _ (hr.trans_le hu))
    (Eventually.of_forall fun j => mul_nonneg (sq_nonneg _) (axial_nonneg hν (m u j)))
  have h₁ := le_of_tendsto_of_tendsto (ha _ (hr.trans_le hu)) (ha _ hr)
    (Eventually.of_forall fun j => mul_le_mul_of_nonneg_left (axial_antitone hν (he j)) (sq_nonneg _))
  constructor <;> linarith only [h₀, h₁]

theorem hankel_line (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) {u : ℝ} (hu : 0 < u) (k : ℕ) :
    HankelPositive (fun i : ℕ => line μ (u + i / (k : ℝ))) := by
  obtain ⟨n, hn, ht, hl⟩ := Law.reciprocal_cluster hν hS hp hμ
  let r := fun j => ⌊u * (n j : ℝ)⌋₊
  let m := fun j => ⌊(k : ℝ)⁻¹ * (n j : ℝ)⌋₊
  let index := fun (a j : ℕ) => r j + m j * a
  let z := fun j => factor ν S p (n j) (hn j) / 2
  have hs (a : ℕ) :
      Tendsto (fun j => (index a j : ℝ) / n j) atTop (𝓝 (u + a / (k : ℝ))) := by
    have hb : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
    have hr : Tendsto (fun j => (r j : ℝ) / n j) atTop (𝓝 u) :=
      (tendsto_nat_floor_mul_div_atTop hu.le).comp hb
    have hm : Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 (k : ℝ)⁻¹) :=
      (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ (k : ℝ)⁻¹)).comp hb
    rw [div_eq_inv_mul]
    exact (hr.add (hm.mul_const (a : ℝ))).congr fun j => by
      simp only [index, Nat.cast_add, Nat.cast_mul]
      ring
  have hf (a : ℕ) : Tendsto (fun j => z j * axial ν (index a j)) atTop
      (𝓝 (line μ (u + a / (k : ℝ)))) := by
    have hd := (tendsto_axial hν hS hp hn ht hl
      (m := index a) (show 0 < u + a / (k : ℝ) by positivity) (hs a)).div_const 2
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hd
    exact hd.congr fun _ => by unfold z; ring
  intro ι _ d b l
  apply ge_of_tendsto (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (hf (l + d i + d j)).const_mul (b i * b j))
  refine Eventually.of_forall fun s => ?_
  have hz : 0 ≤ z s := div_nonneg (sq_nonneg _) two_pos.le
  have he := hankel_axial hν ι (fun i => m s * d i) b (index l s)
  refine (mul_nonneg hz he).trans_eq ?_
  simp only [Finset.mul_sum, index, Nat.mul_add, ← Nat.add_assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem delayed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) {u : ℝ} (hu : 0 < u) :
    ∃ ρ : FiniteMeasure ℝ≥0, ∀ r : ℝ, 0 ≤ r →
      (∫ E : ℝ≥0, Real.exp (-r * E) ∂ρ.toMeasure) = line μ (u + r) := by
  have hc : ContinuousOn (fun r => line μ (u + r)) (Set.Ici 0) :=
    (continuous_line hν hS hp hμ).comp (continuousOn_const.add continuousOn_id)
      fun _ h => add_pos_of_pos_of_nonneg hu h
  have hb (k i : ℕ) : |line μ (u + i / (k : ℝ))| ≤ line μ u := by
    obtain ⟨hn, he⟩ := line_order hν hS hp hμ hu
      (le_add_of_nonneg_right (show 0 ≤ i / (k : ℝ) by positivity))
    rwa [abs_of_nonneg hn]
  obtain ⟨ρ, _, hρ, _⟩ := NonzeroQFT.exists_laplaceExtension_of_meshMoments hc fun k _ =>
    (hankel_line hν hS hp hμ hu k).exists_hausdorff_measure ⟨_, hb k⟩
  exact ⟨ρ, hρ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
