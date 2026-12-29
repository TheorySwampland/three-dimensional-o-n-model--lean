module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Vanishing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Control

/-! # Passage to a probe-normalized field law

The same contact coefficient occurs for both motions and survives every
change of magnetic unit. A lower bound on that change suffices since
the combined insertion tends to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter MeasureTheory Selection
open Speed (spacing)
open FirstZero.Ball (RealWord)
open Trace (Motion)
open Observation (boxLaw tendsto_spacing)
open scoped Topology

private theorem price_map (μ : FieldLaw 2) (b : ℝ) (i : Separate.Test)
    (q : Motion) (c : ℝ) :
    transport (μ.map (fun ω => b • ω)) q i + c * contact (μ.map (fun ω => b • ω)) q i =
      b^i.n * (transport μ q i + c * contact μ q i) := by
  have hs (g : Fin i.n → RealTest) :
      ConformalFieldTheory.Lattice.insert (μ.map (fun ω => b • ω)) i.l i.f g =
        b^i.n * ConformalFieldTheory.Lattice.insert μ i.l i.f g := by
    unfold ConformalFieldTheory.Lattice.insert
    simp only [RealWord,mixedMoment_map_smul,Finset.mul_sum]
  rw [transport,contact,hs,hs,transport,contact]
  ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    {μ : FieldLaw 2} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hl : HasFieldLimit atTop (fun k => law ν S (probeUnit ν S p) (spacing (t k))) μ)
    {c : ℝ × ℕ → ℝ} (ha : ∀ i : Separate.Test, 0 < i.n → ∀ q : Motion, Tendsto
      (fun z : ℝ × ℕ => transport (boxLaw hν S (t z.2)) q i +
        c z * contact (boxLaw hν S (t z.2)) q i) (atTop.curry atTop) (𝓝 0))
    (i j : Separate.Test) (hi : 0 < i.n) (hj : 0 < j.n) : determinant μ i j = 0 := by
  obtain ⟨L,_,hL,_,hc⟩ := probe_comparable hν hS hp
  let Z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  let X (k) := law ν S (probeUnit ν S p) (spacing (t k))
  have hb := (tendsto_spacing.comp (ht.comp second)).eventually hc
  have hp' := (ht.comp second).eventually (Observation.eventually_pos hν hS hp)
  have hh (k : Separate.Test) (hk : 0 < k.n) (q : Motion) :
      Tendsto (fun z : ℝ × ℕ => transport (X z.2) q k + c z * contact (X z.2) q k)
        (atTop.curry atTop) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he : 0 < L^k.n * ε := by positivity
    filter_upwards [hb,hp',Metric.tendsto_nhds.mp (ha k hk q) _ he] with z hz hpos he'
    simp only [Function.comp_apply] at hpos hz
    rw [Real.dist_eq,sub_zero,boxLaw,law_change_probe ν hS Z hpos,price_map,abs_mul,
      abs_of_pos (pow_pos (mul_pos (Z _).property hpos) _)] at he'
    rw [Real.dist_eq,sub_zero]
    exact lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hL.le hz.1 k.n) (abs_nonneg _)).trans_lt he') (pow_pos hL _).le
  have H (k : Separate.Test) (q : Motion) :
      Tendsto (fun z : ℝ × ℕ => contact (X z.2) q k) (atTop.curry atTop) (𝓝 (contact μ q k)) :=
    (ConformalFieldTheory.Lattice.tendsto_insert hl k.l k.f (q.mark ∘ k.f)).comp second
  have hu := ((hh i hi .special).mul (H j .dilation)).sub
    ((hh j hj .dilation).mul (H i .special))
  rw [zero_mul,zero_mul,sub_zero] at hu
  have : ((atTop : Filter ℝ).curry (atTop : Filter ℕ)).NeBot := by
    constructor
    intro hb
    have h : ∀ᶠ _ : ℝ × ℕ in atTop.curry atTop, False := by simp [hb]
    obtain ⟨_,h'⟩ := (eventually_curry_iff.mp h).exists
    exact h'.exists.choose_spec
  exact tendsto_nhds_unique ((determinant_tendsto hl i j).comp second)
    (hu.congr (fun z => (subtract_contact (X z.2) i j (c z)).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
