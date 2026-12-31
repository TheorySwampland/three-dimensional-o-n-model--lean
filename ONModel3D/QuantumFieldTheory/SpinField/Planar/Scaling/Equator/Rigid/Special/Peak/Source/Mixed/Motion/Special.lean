module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Motion.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Motion.Dilation

/-! Two inversions separated by a translation recover every special transformation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical NonGaussian
open UniqueCFT (sqLength specialMap specialDenom)
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (A : Table u ν t X) (ht : Tendsto t u atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hx : Mixed.Scalar u t X)
    (v : Fin m → Symbol) (d : ℝ)

include ht hν hx

open UniqueCFT (sqLength_pos)

theorem acts_special (hK : SpecialWard A v d) (b : Point 2) :
    Acts A d (specialMap b) (fun x => (specialDenom b x)⁻¹) v := by
  have hc : Continuous (specialDenom b) := by unfold specialDenom sqLength dotProduct; fun_prop
  refine fun {z} => acts_dense A v d (g := specialMap b) (k := fun x => (specialDenom b x)⁻¹) ?_ ?_ ?_ ?_
  · exact fun _ h _ h' => UniqueCFT.specialMap_injective (inv_pos.mp h) (inv_pos.mp h')
  · intro x hp
    unfold specialMap
    exact (hc.continuousAt.inv₀ (inv_pos.mp hp).ne').smul
      (by unfold sqLength dotProduct; fun_prop)
  · exact fun _ hp => hc.continuousAt.inv₀ (inv_pos.mp hp).ne'
  intro z hz h0 hp
  let y := fun i => UniqueCFT.Kelvin.inv (z i) - b
  have hn (i) : z i ≠ 0 := fun e => h0 i (congrFun e 0)
  have hi : Function.Injective (UniqueCFT.Kelvin.inv ∘ z) := UniqueCFT.Kelvin.inv_bijective.1.comp hz
  have hi' : Function.Injective y := fun _ _ e => hi (sub_left_inj.mp e)
  have hy : A.H m v y = A.H m v (UniqueCFT.Kelvin.inv ∘ z) := by
    simpa only [y,sub_eq_add_neg,add_comm (-b),Function.comp_apply] using
      A.translate ht hν hx v hi (-b)
  have hd (i) : sqLength (y i) * sqLength (z i) = specialDenom b (z i) :=
    Reflect.denominator (hn i) b
  have hq (i) : 0 < sqLength (y i) :=
    pos_of_mul_pos_left ((hd i).symm ▸ inv_pos.mp (hp i)) (sqLength_pos (hn i)).le
  have he : specialMap b ∘ z = UniqueCFT.Kelvin.inv ∘ y := funext fun i => Reflect.transform (hn i) b
  have h : Acts A d UniqueCFT.Kelvin.inv (fun x => (sqLength x)⁻¹) v := acts_inversion A ht hν hx v d hK
  rw [h hz (fun i => inv_pos.mpr (sqLength_pos (hn i))),← hy,
    h hi' (fun i => inv_pos.mpr (hq i)),← mul_assoc,he]
  congr 1
  unfold scales
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm,← Real.mul_rpow (inv_pos.mpr (hq i)).le (inv_pos.mpr (sqLength_pos (hn i))).le,
    ← mul_inv,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
end

/-! Append a positive dilation to a covariance law with reciprocal weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical NonGaussian
open UniqueCFT (sqLength specialMap specialDenom)
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (A : Table u ν t X) (v : Fin m → Symbol) (d : ℝ)

theorem acts_extend (hD : ScaleWard A v d) {g : Point 2 → Point 2} {k : Point 2 → ℝ}
    (hg : InjOn g {x | 0 < k x}) (h : Acts A d g (fun x => (k x)⁻¹) v)
    {r : ℝ} (hr : 0 < r) : Acts A d (fun x => r • g x) (fun x => r / k x) v := by
  intro z hz hp
  have hk (i) : 0 < k (z i) := inv_pos.mp (pos_of_mul_pos_right (by rw [← div_eq_mul_inv]; exact hp i) hr.le)
  have hi : Function.Injective (g ∘ z) := fun i j e => hz (hg (hk i) (hk j) e)
  rw [h hz (fun i => inv_pos.mpr (hk i)),acts_scale A v d hD hr hi (fun _ => hr),← mul_assoc]
  congr 1
  unfold scales
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm,← Real.mul_rpow hr.le (inv_pos.mpr (hk i)).le,← div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
