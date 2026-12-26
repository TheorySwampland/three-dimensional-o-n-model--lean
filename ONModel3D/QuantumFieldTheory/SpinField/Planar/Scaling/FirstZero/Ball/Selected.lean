module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Visible
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Recover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Polar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Real
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! For a full limit all dyadic tails can be assigned the very same
law. Thus the open-set recovery with a linear change of windows
applies directly in the complex two-point unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Collision Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {h r ε : ℝ} {T : RealTest →ₗ[ℝ] RealTest} {A : Source}

private theorem on_tail (hw : Input ν S z μ Δ) (U : Return.Tail) :
    HasFieldLimit (U.val : Filter ℕ) (Orbit.lawAt ν S z) μ := by
  have ht := Orbit.mesh_tendsto U
  refine ⟨hw.limit.1.comp ht, fun n f => ?_⟩
  obtain ⟨hi,hj,hl⟩ := hw.limit.2 n f
  exact ⟨hi,fun j => hj (NonGaussian.Harmonic.Magnetic.mesh j),hl.comp ht⟩

theorem selected (hw : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) : ∃ q, Orbit.Selected ν S z μ Δ q := by
  let F : Return.Tail → FieldLaw 2 := fun _ => μ
  have hf (U : Return.Tail) : Orbit.Sample ν S z (F U) Δ U :=
    ⟨hw.toRegular,hw.raw,hg,on_tail hw U,hw.reconstructs,hu,regular hw⟩
  obtain ⟨q,hd,hu',hcd,hcu⟩ := Orbit.dense_return (F := F) hf
  exact ⟨q,hf q.main,hw.strict,Orbit.returns_down (q := q) (F := F) hf hd hcd,
    Orbit.returns_up (q := q) (F := F) hf hu' hcu⟩

theorem realword_smul {n : ℕ} {l : Fin n → Fin 2} {f g : Fin n → RealTest}
    (c : Spacing) (he : RealWord μ l f = RealWord μ l g) :
    RealWord (Orbit.change c μ) l f = RealWord (Orbit.change c μ) l g := by
  rw [RealWord,RealWord,Orbit.change,mixedMoment_map_smul,mixedMoment_map_smul]
  exact congrArg (c.val ^ n * ·) he

theorem recover (hw : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hs : Shape h r) (ht : Acts Δ T)
    (ha : SupportedIn (axialBall h r) A) (he : 0 < ε)
    (hc : Local.Common μ μ (axialBall h r) T A ε) :
    ∃ V : Set (Point 2), IsOpen V ∧ V.Nonempty ∧ 0 ∉ V ∧
      ∀ {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest),
        (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ V) →
        RealWord μ l f = RealWord μ l (T ∘ f) := by
  obtain ⟨q,hq⟩ := selected hw hg hu
  obtain ⟨V,hV,hne,hd,hv⟩ := Local.open_visible hq hs.isOpen hs.nonempty ha he
  have hm : Local.Match μ μ (axialBall h r) T Δ :=
    ⟨regular hw, regular hw, hu, by linarith only [hw.lower], by linarith only [hw.upper],
      hq.square_zero, fun hf => (ht.inside hs hf).1,
      fun hf hg => ht.price_eq hu (hs.good hf) (hs.good hg)⟩
  have ha' := hm.diagonal hs.isOpen ha hc hd hv
  have hw' := ha'.words hm.left hm.right (fun hf => hm.maps ⟨hf.1,hf.2.trans hd⟩)
  exact ⟨V,hV,hne,fun hz => hs.not_mem (hd hz),fun l f hf => hw'.real hm.left hm.right hV l f hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
