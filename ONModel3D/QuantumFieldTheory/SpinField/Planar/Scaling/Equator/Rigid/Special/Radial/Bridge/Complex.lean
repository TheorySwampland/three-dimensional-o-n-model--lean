module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Approx
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar outer charge extends uniquely to a complex linear
functional with that real part. Plane readings are real on the
physical real fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open UniqueCFT.Geometry.Wedge (Motion)
open UniqueCFT.Modular.Inclusion (Ground)
open Thermal.Exclusion.Delete.Exterior.Shell renaming velocity → shellVelocity
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth)
open Flux (charge enlarge enlarge_smooth enlarge_compact)

open scoped Topology InnerProductSpace ContDiff

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Experiment u P H)
    {U : ℝ → Motion H} {V : Motion H} {x : H}
    {R D r a b c : ℝ}

local notation "η₀" => (Fin.elim0 : Fin 0 → Mark)

open Flux (density)
open Selection.Network.Mobius

variable [CompleteSpace H] [CompleteSpace P.E] {W : Point 2 → Point 2}

private theorem density_integrable (hD : 32*E.b < D) (hR : 2^14*D < R)
    (hW : Continuous W) (x : H) :
    Integrable (density (E.response R η₀ 0 x) W (enlarge D)) := by
  have hd : 0 < D := by linarith only [E.positive,hD]
  refine Continuous.integrable_of_hasCompactSupport (Flux.density_continuous (enlarge_smooth D) hW
    (fun _ hy => E.continuous_response (E.empty_shell (by linarith only [hd,hR]) hD hy) η₀ x)) ?_
  exact (shell_compact hd).of_isClosed_subset (isClosed_tsupport _) (Flux.density_support _ _ _)

def realCharge (hD : 32*E.b < D) (hR : 2^14*D < R)
    (hW : Continuous W) : H →L[ℝ] ℝ where
  toFun x := charge (E.response R η₀ 0 x) W (enlarge D)
  map_add' x y := by
    rw [charge,charge,charge,← integral_add (E.density_integrable hD hR hW x)
      (E.density_integrable hD hR hW y)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [density,response_apply,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [charge,RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [density,response_apply,map_smul,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  cont := E.outer_continuous hD hR hW

def outerCharge (R D : ℝ) (W : Point 2 → Point 2) : H →L[ℂ] ℂ := by
  classical
  exact if h : 32*E.b < D ∧ 2^14*D < R ∧ Continuous W then
    StrongDual.extendRCLike (𝕜 := ℂ) (E.realCharge h.1 h.2.1 h.2.2)
  else 0

theorem outer_re (hD : 32*E.b < D) (hR : 2^14*D < R)
    (hW : Continuous W) (x : H) :
    (E.outerCharge R D W x).re = charge (E.response R η₀ 0 x) W (enlarge D) := by
  rw [outerCharge,dite_eq_left ⟨hD,hR,hW⟩]
  exact StrongDual.re_extendRCLike_apply (𝕜 := ℂ) (E.realCharge hD hR hW) x

private theorem imaginary_zero {n : ℕ} {z : Config 2 n} (hz : E.Clear R z) (η : Fin n → Mark)
    (hx : ∀ v, (⟪E.j v,x⟫_ℂ).im = 0) :
    E.mixed R η z (Complex.I • x) = 0 := by
  obtain ⟨_,_,h⟩ := E.test_array hz
  have ht : Tendsto (fun e => (z,e)) (fine n) (𝓝 z ×ˢ fine n) :=
    tendsto_const_nhds.prodMk tendsto_id
  refine tendsto_nhds_unique (E.limit hz η _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ht.eventually h] with e he
  obtain ⟨y,hy⟩ := (he η).1.reads
  rw [E.test_apply hz.pos hy]
  obtain ⟨v,rfl,_⟩ := hy
  rw [inner_smul_right,Complex.I_mul_re,hx,neg_zero]

theorem outer_im (hD : 32*E.b < D) (hR : 2^14*D < R)
    (hW : Continuous W)
    (hreal : ∀ v w, (⟪E.j v,E.p (R/2) (E.j w)⟫_ℂ).im = 0)
    (hx : x ∈ Set.range E.j) : (E.outerCharge R D W (E.p (R/2) x)).im = 0 := by
  obtain ⟨w,rfl⟩ := hx
  have he := E.outer_re hD hR hW (Complex.I • E.p (R/2) (E.j w))
  rw [map_smul,smul_eq_mul,Complex.I_mul_re] at he
  have hd : 0 < D := by linarith only [E.positive,hD]
  have hz : charge (E.response R η₀ 0 (Complex.I • E.p (R/2) (E.j w))) W (enlarge D) = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ shell D
    · have hc := E.empty_shell (t := R) (by linarith only [hd,hR]) hD hy
      simp only [density,response_apply,E.imaginary_zero hc _ (fun v => hreal v w),
        mul_zero,Finset.sum_const_zero,Pi.zero_apply]
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (Flux.density_support _ _ _ h))
  exact neg_eq_zero.mp (he.trans hz)

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
