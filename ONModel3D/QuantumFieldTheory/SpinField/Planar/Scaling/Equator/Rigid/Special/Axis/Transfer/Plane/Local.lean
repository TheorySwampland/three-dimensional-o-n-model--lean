module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net
public import UniqueCFT.Analysis.Modular.Algebra

/-! Bounded real digit approximations produce local vectors in the physical plane net. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Scaling Filter MeasureTheory
open Scaling.Equator.Loop.Time
open Recovery.Plane
open Recovery.Plane.Hole (Reading)
open NonGaussian (betaChi)
open UniqueCFT.Entropy UniqueCFT.Modular
open scoped Topology Matrix.Norms.L2Operator

private theorem multiplier_dagger (b : ℕ → Reading) :
    Light.Recover.dagger (Reading.multiplier b) = Reading.multiplier b := by
  apply Subtype.ext
  funext i
  let f : UniqueCFT.Entropy.Pattern (Light.Patch.total i) → ℂ := fun j => ((b i.1).wave i j : ℂ)
  have hf : star f = f := funext fun j => Complex.conj_ofReal ((b i.1).wave i j)
  have hd : star (Matrix.diagonal f) = Matrix.diagonal f := by
    change (Matrix.diagonal f).conjTranspose = Matrix.diagonal f
    rw [Matrix.diagonal_conjTranspose,hf]
  change star (Reading.rowMultiplier b i) = Reading.rowMultiplier b i
  unfold Reading.rowMultiplier
  rw [← map_star]
  exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := UniqueCFT.Entropy.Pattern (Light.Patch.total i))) hd

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {D : Set ℂ}

local notation "htU" => ht.mono_left hu
local notation "j₀" => Embedding.j r hν hS ha hl hn hu hv ht he
local notation "K" => localSpace (Light.Plane.localNet hν hv htU D) (Light.Plane.origin hν hv htU)

private theorem reading_dist_le (b : ℕ → Reading) {A : ℕ → Finset Sweep.Site}
    (hs : ∀ i, ∀ k ∈ (b i).s, k.1 ∈ A i) (hA : Light.Plane.InRect V t D (fun i _ => A i))
    (x : space μ) :
    dist (Light.Plane.observe hν hv htU (Reading.multiplier b) (Light.Plane.origin hν hv htU)) (j₀ x) ≤
      dist (Light.Ultra.vector V (Reading.waveSeq b)) (Embedding.physical r hν hS ha hl hn hu hv x) := by
  let L := (Light.Plane.clock hν t).regular V
  let u := Light.Ultra.vector V (Reading.waveSeq b)
  let y := Embedding.magnetic r hν hS ha hl hn hu hv ht he x
  have hOn := Reading.multiplier_on b A hv hs
  have hread : Light.Plane.inject hν hv htU
      (Light.Plane.observe hν hv htU (Reading.multiplier b) (Light.Plane.origin hν hv htU)) =
        L.orthogonalProjectionOnto u := by
    rw [← Light.Plane.inject_observe hν hv htU hA.framed hOn,
      Light.Plane.inject_origin,Light.Ultra.Flow.compress_apply]
    change L.orthogonalProjectionOnto (Light.Ultra.operator V (Reading.multiplier b)
      (Light.Ultra.vector V Light.Wave.state)) = _
    rw [Reading.multiplier_state]
  rw [← (Light.Plane.inject hν hv htU).dist_map,hread,Embedding.j_inject]
  change dist (L.orthogonalProjectionOnto u) y ≤ dist u y.val
  rw [dist_eq_norm,dist_eq_norm]
  have hd := L.norm_orthogonalProjectionOnto_apply_le (u-y.val)
  rw [map_sub,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hd
  exact hd

theorem plane_local_of_scaled_readings (x : space μ) {X : Field 2 → ℝ}
    (hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ))
    (h : ∀ ε > (0:ℝ), ∃ c > (0:ℝ), ∃ (A : ℕ → Finset Sweep.Site) (b : ℕ → Reading),
      (∀ i, ∀ k ∈ (b i).s, k.1 ∈ A i) ∧ Light.Plane.InRect V t D (fun i _ => A i) ∧
      ∀ᶠ n in atTop, (∫ ξ, (c * (b n).value (π n ξ) - X (G ξ))^2 ∂ρ) ≤ ε) :
    j₀ x ∈ K := by
  apply (K).isClosed.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨c,hc,A,b,hs,hA,hfit⟩ := h (ε^2/2) (half_pos (sq_pos_of_pos hε))
  let x' : space μ := ((c⁻¹ : ℝ) : ℂ) • x
  have hx' : ⇑x'.val =ᵐ[μ.toMeasure] fun ω => ((c⁻¹ * X ω : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_smul ((c⁻¹ : ℝ) : ℂ) x.val,hx] with ω hω hX
    change (((c⁻¹ : ℝ) : ℂ) • x.val) ω = _
    rw [hω,Pi.smul_apply,hX,smul_eq_mul,Complex.ofReal_mul]
  have hcost (n : ℕ) : c^2 * (∫ ξ, ((b n).value (π n ξ) - c⁻¹ * X (G ξ))^2 ∂ρ) =
      ∫ ξ, (c * (b n).value (π n ξ) - X (G ξ))^2 ∂ρ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    dsimp only
    rw [← mul_pow,mul_sub,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  let u := Light.Ultra.vector V (Reading.waveSeq b)
  let z' := Embedding.physical r hν hS ha hl hn hu hv x'
  have hLim := (Embedding.Local.distance r hν hS ha hl hn hu hv b x' hx').const_mul (c^2)
  have hsq : c^2 * dist u z'^2 ≤ ε^2/2 := le_of_tendsto hLim
    ((hfit.filter_mono hu).mono fun n hₙ => (hcost n).trans_le hₙ)
  have hnear : c * dist u z' < ε := by
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [mul_pow]
    exact hsq.trans_lt (half_lt_self (sq_pos_of_pos hε))
  let T := Light.Plane.observe hν hv htU (Reading.multiplier b)
  let y := T (Light.Plane.origin hν hv htU)
  have hT : IsSelfAdjoint T := by
    change star T = T
    dsimp only [T]
    rw [Light.Plane.star_observe,multiplier_dagger]
  have hy : y ∈ K := selfAdjoint_mem
    (Light.Plane.observe_mem hν hv htU hA (Reading.multiplier_on b A hv hs)) hT _
  have hj : j₀ x = c • j₀ x' := by
    rw [← Complex.coe_smul]
    dsimp only [x']
    rw [map_smul,smul_smul,← Complex.ofReal_mul,
      mul_inv_cancel₀ hc.ne',Complex.ofReal_one,one_smul]
  refine ⟨c • y,(K).toSubmodule.smul_mem c hy,?_⟩
  rw [dist_comm,hj,dist_smul₀,Real.norm_eq_abs,abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left (reading_dist_le r hν hS ha hl hn hu hv ht he b hs hA x') hc.le).trans_lt hnear

theorem plane_local_of_readings (x : space μ) {X : Field 2 → ℝ}
    (hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ))
    (h : ∀ ε > (0:ℝ), ∃ (A : ℕ → Finset Sweep.Site) (b : ℕ → Reading),
      (∀ i, ∀ k ∈ (b i).s, k.1 ∈ A i) ∧ Light.Plane.InRect V t D (fun i _ => A i) ∧
      ∀ᶠ n in atTop, (∫ ξ, ((b n).value (π n ξ) - X (G ξ))^2 ∂ρ) ≤ ε) :
    j₀ x ∈ K := by
  refine plane_local_of_scaled_readings r hν hS ha hl hn hu hv ht he x hx fun ε hε => ?_
  obtain ⟨A,b,hs,hA,hb⟩ := h ε hε
  exact ⟨1,one_pos,A,b,hs,hA,by simpa only [one_mul] using hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
