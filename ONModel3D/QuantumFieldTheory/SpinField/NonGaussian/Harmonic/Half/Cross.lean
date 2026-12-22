module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Gap

/-! The two diagonal cuts give bounded holomorphic slices on the same real quadrant. The delay can depend on the finite words but is independent of the transverse parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

open Critical.Rotation (Slice Cross rightPlane half normal tangent continuous_tangent)
variable {P Q : Frame} {Y Z c n τ : Point 2}

open Critical.Rotation (plus_forward minus_forward minus_tangent plus_tangent shift_plus shift_minus)
open Set

variable [f.NeBot] {w u : Side P} {i j : Fin 3}

def Gap.extension (g : Gap w u Q c) (h : Limit.Joint ν η f v)
    (hn : PacketNormal Q.mirror n) (hτ : Q.mirror.level τ = 0) :
    Slice rightPlane (fun s t => pair ν f v w u (c+c+(s • n + t • τ))) := by
  let x := (gram h Q).vector g.first
  let y := (gram h Q).vector g.second
  let d : Direction Q := normal hn
  let b : ℝ → Offset Q := tangent hn hτ
  let T (t : ℝ) := translate h (b t) y
  refine ⟨fun z t => ⟪x,complexTime h d z (T t)⟫_ℂ,‖x‖ * (2*‖y‖),
    by positivity,?_,?_,?_,?_⟩
  · have ht : Continuous T := (continuous_translate h y).comp (continuous_tangent hn hτ)
    have hc : ContinuousOn (fun a : ℂ × ℝ => complexTime h d a.1) (rightPlane ×ˢ univ) :=
      (continuous_complexTime h d).comp continuous_fst.continuousOn (fun _ hz => hz.1)
    exact continuousOn_const.inner (hc.clm_apply (ht.comp continuous_snd).continuousOn)
  · exact fun t => differentiable_complexTime_inner h d x (T t)
  · intro z hz t
    apply (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
    apply ((complexTime h d z).le_of_opNorm_le (complexTime_norm_le h d z hz) _).trans
    exact mul_le_mul_of_nonneg_left (translate_contraction h (b t) y) (by norm_num)
  · intro s hs t
    change 0 < s at hs
    rw [complexTime_real h d _ hs]
    change ⟪(gram h Q).vector g.first,translate h (P := Q) (d.displacement s hs.le)
      (translate h (b t) ((gram h Q).vector g.second))⟫_ℂ = _
    rw [← translate_add,translate_vector,(gram h Q).inner_vector]
    exact g.entry_eq h ((d.displacement s hs.le : Offset Q) + b t)

theorem cross (h : Limit.Joint ν η f v) (hij : i ≠ j) (w u : Side P) :
    ∀ᶠ r : ℝ in atTop, Cross rightPlane (fun s t =>
      pair ν f v w u (Critical.Rotation.shift i j (2*r) s t)) := by
  have hp : 0 < (negativeDiagonal i j hij).mirror.level (Critical.Rotation.axis i) := by
    simp [negativeDiagonal,negativeDiagonalFieldMirror,Critical.Rotation.axis,hij.symm]
  have hn : 0 < (diagonal i j hij).mirror.level (Critical.Rotation.axis i) := by
    simp [diagonal,diagonalFieldMirror,Critical.Rotation.axis,hij.symm]
  filter_upwards [gaps w u hp,gaps w u hn] with r hu hv
  constructor
  · simp only [shift_plus]
    exact ⟨hu.extension h (plus_forward hij) (minus_tangent hij)⟩
  simp only [shift_minus]
  exact ⟨hv.extension h (minus_forward hij) (plus_tangent hij)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
