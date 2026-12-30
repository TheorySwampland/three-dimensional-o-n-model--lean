module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Slice

/-! A compact Euclidean test strictly before the remaining word gives a
joint vector by integration in the heat gap. The proof first tests the
identity on translated plane slabs and then on general spacetime tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Probe
open Rigid.Special.Axis.Margin.Sequence (timePull)
open Rigid.Special.Axis.MagneticNet (independentSlab independentSlab_fourth_limit
  independentSlab_fourth_bound weighted weighted_apply componentEvalL)
open Recovery.Plane (space vacuum project planeSpace futureSpace Realization)
open Selection.Letter.Packet.Field.Annulus renaming move → sampleMove
open Equator.Loop.Time
open UniqueCFT.GNS.Spectrum.Wick (packetTest physics pointLaplace damping totalTail)
open scoped Topology InnerProductSpace ENNReal

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)}

variable (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (T : Traces hM.1) (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto (fun n => T.product (physical_clock r hν hS ha hl hn hu hv ht he) n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry)))))
    {m : ℕ} (l : Fin m → Fin 2) (φ : Test 2 m) {s : ℝ} (D : HeatGap s)
    {v : Lp ℂ 2 Q.toMeasure} (hv' : v ∈ futureSpace Q)
    (hy : I (joint hr had hw l φ) = project Q v)
    {g : Field 2 → ℝ} (hg : ⇑(timePull hν hS ha hl s v) =ᵐ[Q.toMeasure] fun w => (g w : ℂ))
    (hg' : MemLp g 4 Q.toMeasure)
    (i : Fin 2) {f : RealTest} (hf : HasCompactSupport ⇑f) (hi : D.Inside f)

include r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw T I hI l φ D hv' hy hg hg' hf hi

theorem slot_read (u : space Q) :
    (∫ w, star (u.val w) * ((g w * w (componentTest i (swapTest f)) : ℝ) : ℂ) ∂Q.toMeasure) =
      D.functional φ ((innerSL ℂ u).comp (I.toContinuousLinearMap.comp
        (joint hr had hw (Fin.cons i l : Fin (m+1) → Fin 2)))) f := by
  let P := (weighted u hg').comp (componentEvalL hM.1 i)
  refine (weighted_apply u hg' (MagneticNet.component_four hM.1 i (swapTest f))).symm.trans ?_
  refine D.of_slabs φ _ T i P ?_ ?_ hf hi
  · intro k c hc y
    let X (w : Field 2) := T.read i k y (sampleMove (Pi.single 0 c) w)
    obtain ⟨h₁,h₂,h₃⟩ := independentSlab_fourth_limit hν hS ha hl hp hQ T i k c y
    have hX : MemLp X 4 Q.toMeasure := h₂.mono_exponent (by norm_num)
    have ht₄ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h₁ X hX).mpr h₃
    have hl₄ := ((weighted u hg').continuous.tendsto _).comp ht₄
    let b := traceMark T i k y
    have hc' := D.left.trans_le hc.1
    have hd : 0 < s - c := sub_pos.mpr (hc.2.trans_lt D.right)
    obtain ⟨F,hF⟩ := exists_heated r hν hS ha hl hn hu hv ht he hp hQ b hd
    have hs := insert_between r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw T I hI b hc' hd hF l φ
    rw [hy] at hs
    have hp' := paired_between r hν hS ha hl hn hu hv ht he u b hc' hd (sub_add_cancel s c)
      hv' hg hg' hX hF
    rw [hs] at hp'
    have hph := (weighted_apply u hg' hX).trans hp'.symm
    rw [hph] at hl₄
    rw [HeatGap.slice,D.cut_eq hc]
    exact hl₄
  · intro k
    obtain ⟨C,hC,hb⟩ := independentSlab_fourth_bound hν hS ha hl hp hQ hM.1 i k
    refine ⟨‖weighted u hg'‖ * C.toReal,by positivity,fun n t y => ?_⟩
    refine ((weighted u hg').le_opNorm ((hb n t y).1.toLp _)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hC (hb n t y).2

/-- Add one factor on the left of a positive-time word. -/
theorem insert_factor {w : Lp ℂ 2 Q.toMeasure}
    (hw' : ⇑w =ᵐ[Q.toMeasure] fun ω => ((g ω * ω (componentTest i (swapTest f)) : ℝ) : ℂ)) :
    ∃ χ : Test 2 (m+1), (∀ p ∈ Momenta (m+1), physics χ p = pointLaplace f (p 0) *
      (damping s (totalTail (Fin.tail p)) * physics φ (Fin.tail p))) ∧
      I (joint hr had hw (Fin.cons i l : Fin (m+1) → Fin 2) χ) = project Q w := by
  obtain ⟨χ,hχ,hL⟩ := D.exists_integral φ hf hi
  refine ⟨χ,hχ,ext_inner_left ℂ fun u => ?_⟩
  have h := slot_read r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw T I hI l φ D hv' hy hg hg'
    i hf hi u
  rw [← hL] at h
  refine h.symm.trans ?_
  change _ = ⟪u,(planeSpace Q).orthogonalProjectionOnto w⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw'] with ω hω
  rw [RCLike.inner_apply,starRingEnd_apply,hω,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
