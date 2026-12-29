module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Table

/-! Projection to a larger box and covariance of the private average. Along any finite signed symmetry, the relabelled table reads the corresponding transformed radial vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Reference Meet.Reading
open Stress
open Equator.Rigid (normalizedKernel normalizedLaw)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) {n : ℕ}

open Meet.Restart.Tagged.Omit (transform)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (action fixed)
open Reference.LocalTest (regular)
open scoped ENNReal

theorem refine {T : Finset Site} (ht : T ⊆ box n) (g : (↥T → A) → ℝ) :
    ∃ f : (↥(box n) → A) → ℝ, mean v.W n f = value v.W T g := by
  let f := fun x => g (project ht x)
  refine ⟨f,funext fun ω => ?_⟩
  have he (S : Finset Site) (x : ↥S → A) :
      (v.W.sensor.given ω).real (event S x) = probability v.W S x ω := by
    rw [measureReal_def,event,Reference.Sensor.given_cylinder,ENNReal.toReal_ofReal]
    · rfl
    exact Finset.prod_nonneg fun i _ => ((v.W.sensor.read ω i.val).positive (x i)).le
  rw [mean,value]
  simp_rw [← he]
  have hh : Set.MapsTo (project (A := A) ht) (Finset.univ : Finset (↥(box n) → A))
      (Finset.univ : Finset (↥T → A)) := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hh
    (fun x => f x * (v.W.sensor.given ω).real (event (box n) x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← fiber _ ht x,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => by rw [show f y = _ from congrArg g (Finset.mem_filter.mp hy).2]

theorem onTest {x : regular v.fixed} {f : (↥(box n) → A) → ℝ}
    (hx : x.val = (Hilbert.tests v.q).expand (box n) f) (g : Group3) :
    (v.U.onTest v.fixed g x).val = (Hilbert.tests v.q).expand (box n) (f ∘ v.U.pattern g n) := by
  rw [v.U.onTest_apply,hx,v.U.operator_expand]

theorem rotated (f : (↥(box n) → A) → ℝ) (g : Group3) :
    (v.cylinder (f ∘ v.U.pattern g n)).read v.system =
      action v.system v.orthogonal g ((v.cylinder f).read v.system) := by
  rw [← Annulus.Local.read_transform]
  apply congrArg (Radial.inward v.system 0 (Model.ball n))
  apply Subtype.ext
  apply Lp.ext
  refine ((v.cylinder _).represents v.system).trans (Filter.EventuallyEq.trans ?_
    (((v.cylinder f).transform g).represents v.system).symm)
  have ht := v.equivariant.pattern v.U v.sites (fun _ => rfl)
  filter_upwards [ht] with ω hω
  let e : Equiv.Perm (↥(box n) → A) :=
    ⟨v.U.pattern g n,v.U.pattern g⁻¹ n,
      fun x => by simpa only [inv_inv] using v.U.pattern_inv g⁻¹ n x,v.U.pattern_inv g n⟩
  refine Fintype.sum_equiv e _ _ fun x => congrArg (f (v.U.pattern g n x) * ·) (hω g n x).symm

private theorem agree {f g : (↥(box n) → A) → ℝ}
    (h : (Hilbert.tests v.q).expand (box n) f = (Hilbert.tests v.q).expand (box n) g) :
    (v.cylinder f).read v.system = (v.cylinder g).read v.system := by
  have he := mean_norm v.actual.draw (by decide : 0 < 2) n (f-g)
  rw [← Meet.Reading.Tests.expand_sub,h,sub_self,← toReal_eLpNorm (f := ⇑(0 : Hilbert v.q)),
    eLpNorm_congr_ae (Lp.coeFn_zero ℝ _ v.q.toMeasure),eLpNorm_zero,ENNReal.toReal_zero] at he
  have hx : MemLp (mean v.W n (f-g)) (↑(2:ℕ)) (normalizedLaw Q).toMeasure :=
    mean_mem _ _ _ _ _
  have hz := (lpNorm_eq_zero hx (by simp)).mp (le_antisymm he lpNorm_nonneg)
  apply congrArg (Radial.inward v.system 0 (Model.ball n))
  apply Subtype.ext
  apply Lp.ext
  refine ((v.cylinder f).represents v.system).trans (Filter.EventuallyEq.trans ?_
    ((v.cylinder g).represents v.system).symm)
  filter_upwards [hz] with ω hω
  exact sub_eq_zero.mp (by simpa only [mean,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Pi.zero_apply]
    using hω)

theorem invariant (f : (↥(box n) → A) → ℝ) {x : v.U.Sym v.fixed}
    (hx : (v.U.I v.fixed x).val = (Hilbert.tests v.q).expand (box n) f) :
    (v.cylinder f).read v.system ∈ fixed v.system v.orthogonal := by
  intro g
  rw [← rotated]
  apply agree
  rw [← onTest v hx,v.U.invariant,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
