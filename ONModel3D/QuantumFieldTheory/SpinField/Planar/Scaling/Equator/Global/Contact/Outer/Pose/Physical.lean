module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Pose

/-! The moving sample has compact support in the limiting frame.
Local compression then gives the physical product comparison. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Metric Set Critical MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (resolvent)
open Loop.Time
open Loop.Time.Light
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}

/-- A bounded sampled window lies eventually in a compact set in the limiting frame. -/
theorem pose_at (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)
    {ω : ℕ → Circle × ℂ} (hω : ∀ i, (ω i).2 ∈ Sweep.cell)
    {θ : Circle} (hθ : Tendsto (fun i => (ω i).1) U (𝓝 θ))
    {P X : Set ℂ} (hP : Sweep.Window P) (hX : IsOpen X) (hPX : closure P ⊆ X) :
    Light.Plane.At V t (rotation θ ⁻¹' X) (Lower.Contact.test t ω P) := by
  obtain ⟨R,hR⟩ := hP.bounded.closure.exists_norm_le
  have hPX' : closure P ⊆ X ∩ ball 0 (R+1) := by
    intro z hz
    refine ⟨hPX hz,?_⟩
    rw [mem_ball,dist_zero_right]
    exact (hR z hz).trans_lt (lt_add_one R)
  obtain ⟨K,hK,hKX,hsite⟩ := Lower.Rectangle.pose_closed (Real.tendsto_exp_atTop.comp ht)
    hω hθ hP (hX.inter isOpen_ball) hPX'
  have hcompact : IsCompact K := isCompact_iff_isClosed_bounded.mpr
    ⟨hK,isBounded_ball.subset (hKX.trans inter_subset_right)⟩
  refine ⟨rotation θ ⁻¹' K,(rotation θ).toHomeomorph.isCompact_preimage.mpr hcompact,
    preimage_mono (hKX.trans inter_subset_left),?_⟩
  apply Filter.Eventually.filter_mono hV
  apply Light.eventually_mesh.mpr
  filter_upwards [hsite] with i hi
  exact .of_forall fun n => .of_forall fun _ x hx => by
    simpa only [Light.Plane.samplePoint,Real.exp_neg,Function.comp_apply] using hi x hx

/-- Local compression of the left reading and membership of the right reading
give product tests in the two physical local algebras. -/
theorem Products.of_local {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) {p q : Patch} {D E : Set ℂ}
    (hP : Light.Plane.At V t D p) (hQ : Light.Plane.At V t E q)
    (hgrid : ∀ᶠ j : Index in V, p j.1 j.2.1 ∪ q j.1 j.2.1 ⊆ Plane.layer j.2.1)
    (h₁ : ∀ X Y, Wave.On V p X → Wave.On V q Y →
      Multiply.Local (Light.Plane.realize hν hV ht) (Light.Plane.localNet hν hV ht D)
        (Ultra.operator V Y) (Ultra.operator V X))
    (h₂ : ∀ Y, Wave.On V q Y → Light.Plane.observe hν hV ht Y ∈ Light.Plane.localNet hν hV ht E) :
    Products V (p.joint q) (resolvent (Light.Plane.origin hν hV ht)
      (Light.Plane.localNet hν hV ht D) (Light.Plane.localNet hν hV ht E)) := by
  let Z : Ultra.operators Wave.Layer := ⟨fun _ => 0,⟨0,fun _ => by simp⟩⟩
  have hZ : Wave.On V q Z := by
    unfold Wave.On
    filter_upwards [hgrid] with j hj
    have hq : q.bits j ⊆ Patch.total j := Plane.block_mono le_rfl (Finset.subset_union_right.trans hj)
    have hzero : Matrix.of (fun _ _ : UniqueCFT.Entropy.Pattern (Patch.total j) => (0 : ℂ)) = 0 :=
      Matrix.of_zero
    exact ⟨hq,0,by simp [Z,Wave.onRegion,hzero]⟩
  let Ω := Light.Plane.origin hν hV ht
  let v := Light.Plane.realize hν hV ht
  let w := Light.Plane.inject hν hV ht
  refine Products.of_vacuum p q hgrid w (Light.Plane.realize_origin hν hV ht).symm ?_ ?_ ?_
  · intro X hX
    change Light.Plane.observe hν hV ht X ∈ Light.Plane.localNet hν hV ht D
    rw [← Light.Plane.realize_observe]
    exact (h₁ X Z hX hZ).mem
  · intro Y hY
    exact ⟨Light.Plane.observe hν hV ht Y,h₂ Y hY,
      Light.Plane.inject_observe hν hV ht hQ.framed hY⟩
  · intro X Y hX hY x
    calc
      _ = ⟪x,Recover.pullback v (Ultra.operator V X * Ultra.operator V Y) Ω⟫_ℂ :=
        (Recover.pullback_inner v _ _ _).symm
      _ = ⟪x,Light.Plane.observe hν hV ht X (Light.Plane.observe hν hV ht Y Ω)⟫_ℂ := by
        have he := (h₁ X Y hX hY).product
        change Recover.pullback v (Ultra.operator V X * Ultra.operator V Y) =
          Recover.pullback v (Ultra.operator V X) * Recover.pullback v (Ultra.operator V Y) at he
        rw [he]
        change ⟪x,Recover.pullback v (Ultra.operator V X)
          (Recover.pullback v (Ultra.operator V Y) Ω)⟫_ℂ = _
        simp only [v,Light.Plane.realize_observe]
      _ = _ := by
        dsimp only [w]
        rw [Light.Plane.inject_observe hν hV ht hQ.framed hY,
          Light.Plane.inject_observe hν hV ht hP.framed hX,LinearIsometry.inner_map_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
