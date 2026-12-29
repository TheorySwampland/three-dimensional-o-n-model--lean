module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular

/-! The translated plane trace products at distinct positive times
separate the magnetic time-zero space. At each replacement the remaining
times form the finite exceptional set of the future slab approximation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory NonGaussian
open Probe (Traces Letter)
open Selection.Letter.Packet.Field.Annulus (move)
open Recovery.Plane (space future)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {Q : FieldLaw 2} {M : MomentFamily 2} {q : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q)) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) {hm : RepresentsMoments Q M} (T : Traces hm)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0:ℝ), line Q s ≤ line Q 1 * s ^ (-q))
    (u : space Q)
    (hz : ∀ (k : ℕ) (b : Fin k → Letter) (s : Fin k → ℝ),
      (∀ i, 0 < s i) → Function.Injective s →
      (∫ w, star (u.val w) * ((∏ i, T.read (b i).color (b i).level (b i).point.2
        (move (Pi.single 0 (s i)) w) : ℝ) : ℂ) ∂Q.toMeasure) = 0)

include hν hS ha hl hp hQ hq h₂ hy hd hz

private theorem vanish_mixed (m : ℕ) (f : Fin m → SpinTest 2)
    (hf : ∀ j, HasCompactSupport ⇑(f j) ∧ tsupport ⇑(f j) ⊆ future)
    (k : ℕ) (b : Fin k → Letter) (s : Fin k → ℝ)
    (hs : ∀ i, 0 < s i) (hi : Function.Injective s) :
    (∫ w, star (u.val w) * (((∏ j, w (f j)) *
      ∏ i, T.read (b i).color (b i).level (b i).point.2
        (move (Pi.single 0 (s i)) w) : ℝ) : ℂ) ∂Q.toMeasure) = 0 := by
  classical
  induction m generalizing k with
  | zero => simpa only [Fin.prod_univ_zero,one_mul] using hz k b s hs hi
  | succ m ih =>
    let f' (j : Fin m) := f j.succ
    have hg := mul_eight
      (spin_product_memLp_eight (FirstZero.cluster_regular hν hS hp hQ) f')
      (product_memLp_eight hν hS ha hl hp hQ hm hq h₂ hy hd T b s)
    have hslot := future_slot hν hS ha hl hp hQ T hq h₂ hy hd u hg (Finset.univ.image s)
    refine Eq.trans ?_ (hslot ?_ (f 0) (hf 0).1 (hf 0).2)
    · refine integral_congr_ae (.of_forall fun w => ?_)
      dsimp only
      rw [Fin.prod_univ_succ,mul_assoc,mul_comm (w (f 0))]
    intro i l t ht he y
    let c : Letter := ⟨i,l,0,y⟩
    have hpos : ∀ j : Fin (k+1), 0 < (Fin.cons t s : Fin (k+1) → ℝ) j := by
      intro j
      cases j using Fin.cases with
      | zero => exact ht
      | succ j => exact hs j
    have hin : Function.Injective (Fin.cons t s : Fin (k+1) → ℝ) := by
      apply Fin.cons_injective_of_injective _ hi
      rintro ⟨j,rfl⟩
      exact he (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    refine Eq.trans ?_ (ih f' (fun j => hf j.succ) (k+1) (Fin.cons c b) (Fin.cons t s) hpos hin)
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,c]
    rw [mul_assoc,mul_comm _ (T.read i l y (move (Pi.single 0 t) w))]

theorem trace_total (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) : u = 0 := by
  refine future_eq_zero (FirstZero.cluster_regular hν hS hp hQ) hν hS ha hl hn u ?_
  intro m f hf
  simpa only [Fin.prod_univ_zero,mul_one] using
    vanish_mixed hν hS ha hl hp hQ T hq h₂ hy hd u hz m f hf 0 Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
