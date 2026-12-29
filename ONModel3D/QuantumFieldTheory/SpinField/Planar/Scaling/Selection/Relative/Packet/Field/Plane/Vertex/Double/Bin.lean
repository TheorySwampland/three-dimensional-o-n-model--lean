module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Density

/-! Reflect the same finite record across the plane. Its pair of
streams generates the two-sided record and permits approximating
bounded observables with matrices of the same bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Recovery
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Equator.Rigid (normalizedLaw)
open Recovery.Strong.Magnetic (info)
open Recovery.Block (Generates)
open Recovery.Cell (Row)
open Recovery.Block.Union.Extend (approximate)
open NonGaussian.Charge.Truncation (clip abs_clip clip_eq abs_sub_clip_le)

def testMirror (f : SpinTest 2) : SpinTest 2 :=
  SchwartzMap.compSubConstCLM ℝ (-embed (site 1 0)) (mirrorTest f)

theorem testMirror_apply (f : SpinTest 2) (x : Point 2) :
    testMirror f x = f (Collision.Mirror.point 0 x) := by
  rw [testMirror,SchwartzMap.compSubConstCLM_apply,mirror_test_apply]
  congr 1
  funext i
  rw [Collision.Mirror.point_apply,Collision.Mirror.point_apply]
  cases i using Fin.cases <;> simp [embed]

private theorem mirror_inside {D : Set (Point 2)} {f : SpinTest 2}
    (hf : Block.Inside D f) : Block.Inside (Collision.Mirror.point 0 '' D) (testMirror f) := by
  let R := Collision.Mirror.point 0
  let T := R '' tsupport ⇑f
  have hc : Continuous R :=
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.coordinateFieldMirror 0).reflect.continuous.comp
      (continuous_id.sub continuous_const)
  have hk : IsCompact T := hf.1.image hc
  have hs : Function.support ⇑(testMirror f) ⊆ T := by
    intro x hx
    rw [Function.mem_support,testMirror_apply] at hx
    exact ⟨R x,subset_tsupport _ hx,Collision.Mirror.point_involutive _ x⟩
  exact ⟨HasCompactSupport.of_support_subset_isCompact hk hs,
    (closure_minimal hs hk.isClosed).trans (Set.image_mono hf.2)⟩

def mirroredCuts (c : ℕ → Cut) (i : ℕ) : Cut :=
  ⟨testMirror (c i).test,(c i).level⟩

theorem bits_mirrored (c : ℕ → Cut) (ω : Field 2) :
    bits (mirroredCuts c) ω = bits c (zeroMirror ω) := by
  funext i
  simp only [bits,mirroredCuts,zeroMirror_apply,testMirror]
  rfl

theorem read_mirrored (c : ℕ → Cut) (j : ℕ) (ω : Field 2) :
    Cell.read (mirroredCuts c) j ω = Cell.read c j (zeroMirror ω) :=
  funext fun i => congrFun (bits_mirrored c ω) i.val

theorem mirrored_generates {Q : FieldLaw 2} {D : Set (Point 2)} {c : ℕ → Cut}
    (hm : MeasurePreserving zeroMirror (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure)
    (hc : Generates D (normalizedLaw Q) c) :
    Generates (Collision.Mirror.point 0 '' D) (normalizedLaw Q) (mirroredCuts c) := by
  constructor
  · intro i
    have he : {ω : Field 2 | ω ((mirroredCuts c i).test) = (mirroredCuts c i).level} =
        zeroMirror ⁻¹' {ω : Field 2 | ω (c i).test = (c i).level} := by
      ext ω
      simp only [mirroredCuts,Set.mem_ofPred_eq,Set.mem_preimage,zeroMirror_apply,testMirror]
    refine ⟨mirror_inside (hc.1 i).1,?_⟩
    rw [he,Measure.measure_preimage_of_map_eq_self hm.map_eq hm.measurable.aemeasurable
      ((measurableSet_eq_fun (continuous_eval_const (c i).test).measurable measurable_const).nullMeasurableSet)]
    exact (hc.1 i).2
  · intro f hf
    have hF : Block.Inside D (testMirror f) := by
      refine ⟨(mirror_inside hf).1,(mirror_inside hf).2.trans ?_⟩
      rintro _ ⟨y,⟨x,hx,rfl⟩,rfl⟩
      rwa [Collision.Mirror.point_involutive]
    obtain ⟨g,hg,he⟩ := hc.2 _ hF
    refine ⟨g,hg,?_⟩
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp he] with ω hω
    rw [bits_mirrored]
    simpa only [Function.comp_apply,testMirror,← zeroMirror_apply,zeroMirror_twice] using hω

theorem approximate_mirrored {Q : FieldLaw 2} {D : Set (Point 2)} {c : ℕ → Cut}
    (hm : MeasurePreserving zeroMirror (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure)
    (hc : Generates D (normalizedLaw Q) c)
    (W : Radial.Ambient Q)
    (hW : AEStronglyMeasurable[info D ⊔ info (Collision.Mirror.point 0 '' D)]
      W (normalizedLaw Q).toMeasure)
    (hb : ∀ᵐ ω ∂(normalizedLaw Q).toMeasure, |W ω| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, ∃ M : Row j → Row j → ℝ, (∀ i k, |M i k| ≤ 1) ∧
      (∫ ω, (W ω - M (Cell.read c j ω) (Cell.read c j (zeroMirror ω)))^2
        ∂(normalizedLaw Q).toMeasure) < ε := by
  obtain ⟨j,g,hg⟩ := approximate hc (mirrored_generates hm hc)
    ⟨hW.mk W,hW.stronglyMeasurable_mk.measurable,hW.ae_eq_mk⟩ (Lp.memLp W) hε
  refine ⟨j,fun i k => clip 1 (g (i,k)),fun _ _ => abs_clip zero_le_one _,lt_of_le_of_lt ?_ hg⟩
  have hread : Measurable (Recovery.Block.Union.Extend.pair c (mirroredCuts c) j) :=
    (Cell.measurable_read _ _).prodMk (Cell.measurable_read _ _)
  have hG : Integrable (fun ω => (W ω - g (Recovery.Block.Union.Extend.pair c (mirroredCuts c) j ω))^2)
      (normalizedLaw Q).toMeasure := by
    have hLp : MemLp (g ∘ Recovery.Block.Union.Extend.pair c (mirroredCuts c) j) 2 (normalizedLaw Q).toMeasure := by
      classical
      refine MemLp.of_bound ((measurable_of_finite g).comp hread).aestronglyMeasurable
        (∑ x, ‖g x‖) (.of_forall fun ω => ?_)
      exact Finset.single_le_sum (fun x _ => norm_nonneg (g x)) (Finset.mem_univ _)
    exact ((Lp.memLp W).sub hLp).integrable_sq
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hG ?_
  filter_upwards [hb] with ω hw
  rw [← read_mirrored c j ω]
  let ξ := g (Recovery.Block.Union.Extend.pair c (mirroredCuts c) j ω)
  change (W ω - clip 1 ξ)^2 ≤ (W ω - ξ)^2
  exact sq_le_sq.mpr (by simpa only [clip_eq hw] using abs_sub_clip_le 1 (W ω) ξ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
