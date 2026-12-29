module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.ReportLimit

/-! Read local weights through an exterior projection and keep the actual finite posterior inside the all-moment core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MeasureTheory
open scoped RealInnerProductSpace

theorem times_assoc (f g z : regular hk) : times (times f g) z = times f (times g z) := by
  apply Subtype.ext
  refine Lp.ext ?_
  filter_upwards [times_ae (times f g) z,times_ae f (times g z),times_ae f g,times_ae g z]
    with y ha hb hc hd
  rw [ha,hb,Pi.mul_apply,Pi.mul_apply,hc,hd,Pi.mul_apply,Pi.mul_apply,mul_assoc]

theorem times_comm (f g : regular hk) : times f g = times g f :=
  Subtype.ext (product_swap (four f) (four g))

theorem eliminate_outer (e : Estimates hk) (i : Site) {f : regular hk} (hf : eliminate e i f = f)
    (g : regular hk) :
    eliminate e i (times f (eliminate e i g)) = eliminate e i (times f g) := by
  apply Subtype.ext
  apply condition_eq
  intro S h x
  have hu : eliminate e i (flag S x f) = flag S x f := by rw [eliminate_flag e h,hf]
  change ⟪(Hilbert.tests q).word S x,(times f (eliminate e i g)).val⟫ =
    ⟪(Hilbert.tests q).word S x,(times f g).val⟫
  rw [word_times,word_times]
  refine ((residual q i)ᗮ.inner_starProjection_left_eq_right (cut S x f.val) g.val).symm.trans ?_
  exact congrArg (fun z : regular hk => ⟪z.val,g.val⟫) hu

theorem times_pull (S : Finset Site) (x : ↥S → A) (f g : regular hk) :
    times f ((label (hk := hk)).pull K S x g) = (label (hk := hk)).pull K S x (times f g) := by
  change multiply f _ = _
  simp only [Action.Mask.pull,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact sum_congr rfl fun y _ => congrArg
    ((K.block S y).mass x • ·) (multiply_cut _ _ f g)

theorem times_through (e : Estimates hk) (i : Site) {f : regular hk} (hf : eliminate e i f = f)
    (g h : regular hk) (he : eliminate e i g = eliminate e i h) :
    eliminate e i (times f g) = eliminate e i (times f h) := by
  rw [← eliminate_outer e i hf g,he,eliminate_outer e i hf]

theorem reverse_regular (e : Estimates hk) (S : Finset Site) (f : regular hk) :
    Reverse.stage (source hk) K q S f.val ∈ regular hk := by
  rw [Reverse.stage,Reverse.box_apply,Tests.expand]
  exact Submodule.sum_mem _ fun x _ => (regular hk).smul_mem _ (regular_word e S x)

def finite_step (e : Estimates hk) (S : Finset Site) : Module.End ℝ (regular hk) :=
  (Reverse.stage (source hk) K q S).toLinearMap.restrict fun f hf => reverse_regular e S ⟨f,hf⟩

theorem finite_one (e : Estimates hk) (S : Finset Site) :
    finite_step e S ⟨_,regular_one e⟩ = ⟨_,regular_one e⟩ :=
  Subtype.ext (Reverse.stage_one (source hk) hk (Reverse.positive hk) S)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
