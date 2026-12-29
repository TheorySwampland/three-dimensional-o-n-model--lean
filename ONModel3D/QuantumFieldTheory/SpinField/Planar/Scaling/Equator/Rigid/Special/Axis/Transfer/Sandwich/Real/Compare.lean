module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Coupled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Gram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Phase-weighted moment exchange gives the comparison of the physical and one-leg words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Vacuum (moment pairing Word reverseAdjoint reverseAdjoint_reverseAdjoint)
open Collision MeasureTheory NonGaussian Margin
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open Projection (leg Inside phaseFactor trials)
open Projection.Inversion (region future)
open scoped ComplexConjugate InnerProductSpace

variable {W : JointDistribution 2 (Fin 2)}

theorem trial_of_exchange {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : JointField 2 E (Fin 2)} {d : ℂ}
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hex : ∀ w, JointField.IsLocalWord region w → ∀ f : RealTest, Inside future f →
      d * moment W (w ++ [(0,JointField.complexify f)]) =
        conj d * moment W ((0,JointField.complexify f)::w)) :
    ∀ y ∈ trials A region, ∀ f : RealTest, Inside future f → (⟪y,d • leg A 0 f⟫_ℂ).im = 0 := by
  rintro _ ⟨w,hwloc,c,rfl⟩ f hf
  let a : JointField.Letter 2 (Fin 2) := (0,JointField.complexify f)
  have he : leg A 0 f = A.vector [a] := by
    simp only [leg,Projection.field,JointField.vector,JointField.word,List.map_singleton,
      List.prod_singleton,a]
  have hc : JointField.conjugate (JointField.complexify f) = JointField.complexify f := by
    ext x
    exact Complex.conj_ofReal (f x)
  have ha : A.starWord w = reverseAdjoint w := by
    simp only [JointField.starWord,reverseAdjoint,had]
    rfl
  have hu : reverseAdjoint [a] = [a] := by
    simp only [a,reverseAdjoint,List.reverse_singleton,List.map_singleton,
      Critical.Vacuum.adjointLetter,hc]
  have hleft : ⟪A.vector (A.starWord w),leg A 0 f⟫_ℂ = moment W (w ++ [a]) := by
    rw [he,ha,← Projection.Reeh.pairing_vector hr had hw,pairing,reverseAdjoint_reverseAdjoint]
  have hright : ⟪leg A 0 f,A.vector w⟫_ℂ = moment W (a::w) := by
    rw [he,← Projection.Reeh.pairing_vector hr had hw,pairing,hu]
    rfl
  have hphase : d * ⟪A.vector (A.starWord w),leg A 0 f⟫_ℂ = conj (d * ⟪A.vector w,leg A 0 f⟫_ℂ) := by
    rw [hleft,map_mul,inner_conj_symm,hright]
    exact hex w hwloc f hf
  simp only [inner_add_left,inner_smul_left,inner_smul_right,starRingEnd_self_apply]
  rw [mul_add,mul_left_comm d (conj c),mul_left_comm d c,hphase]
  simp only [Complex.add_im,Complex.mul_im,Complex.conj_im,Complex.conj_re]
  ring

theorem comparison_of_exchange {ν : State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {q : ℝ} {σ : Measure EnergyPoint}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    (h : Law (spatial Q) σ) (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hline : ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q))
    (hex : ∀ w, JointField.IsLocalWord region w → ∀ f : RealTest, Inside future f →
      phaseFactor (q/2) * moment W (w ++ [(0,JointField.complexify f)]) =
        conj (phaseFactor (q/2)) * moment W ((0,JointField.complexify f)::w)) :
    Projection.Comparison W (q/2) (line Q 1) region region := by
  obtain ⟨H,hE,hI,hC,A,hr,ha,hl,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  have hd := fun r hr => le_of_eq (hline r hr)
  obtain ⟨hdense,hclose⟩ := realWindows_cluster hν hS hp hQ h hq hy hd
  have hdif (x y : Point 2) (hxy : x ≠ y) := Reading.pair_difference hν hS hp hQ hxy
  have hk := (Projection.intrinsic hM).1
  obtain ⟨V,hV⟩ := Reading.realize hM.2.2.1 hk hdif h hw hr (ha 0)
    (energy_marginal hν hS hp hQ h) hq (capped hν hS hp hQ hy hd)
  have hm (u : RealTest) (hu : HasCompactSupport ⇑u) :=
    Reading.read_mem hM.2.2.1 hk hdif h (windowOf_smooth u) (windowOf_compact hu)
  have ht := Angle.pair hν hS hp hQ hq h₂ hline hM hw hr (ha 0)
  have hs := Transfer.region_standard_of_ordered
    (fun _ _ => spectralLeg_ordered hV hm ht) hdense hclose
  let S₀ := Transfer.spectralSector hV hm (hclose region) hs
  obtain ⟨θ,hθ,htr⟩ := magnetic_time_reversal hM hr hw ha
  exact Transfer.comparison_of_future_trials S₀ ht hr hl ha hw (by linarith only [hq])
    hθ (trial_of_exchange hr ha hw hex) htr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
