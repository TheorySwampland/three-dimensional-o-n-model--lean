module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector
public import NonzeroQFT.AngularOrderingMargin

/-! Strong continuity of labelled point vectors on the positive ordered
chart, obtained from their mixed Gram formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Set
open scoped Topology InnerProductSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror planeConfigRotation planeRotation rotationConfigEquiv_apply
    differentiable_complexPlaneAction complexPlaneAction_ofReal AngularClusterMargin)

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {i j : Fin 3}
  {h : Reflected M (coordinateFieldMirror i)} {k l : ℕ}

theorem continuous_mirrorPair (i : Fin 3) :
    Continuous (fun p : Config 2 k × Config 2 l => mirrorPair i p.1 p.2) := by
  apply continuous_pi
  intro a
  refine Fin.addCases (fun b => ?_) (fun c => ?_) a
  · simp only [mirrorPair,Fin.append_left]
    exact (coordinateFieldMirror i).reflect.continuous.comp ((continuous_apply b).comp continuous_fst)
  · simp only [mirrorPair,Fin.append_right]
    exact (continuous_apply c).comp continuous_snd

theorem PointFamily.continuous_gram (V : PointFamily h K) (hd : ChartDensity M K)
    (a : Fin k → Fin N) (b : Fin l → Fin N) :
    ContinuousOn (fun p : Config 2 k × Config 2 l => ⟪V.vector k a p.1,V.vector l b p.2⟫_ℂ)
      ({x | Positive i x} ×ˢ {y | Positive i y}) := by
  have hs : MapsTo (fun p : Config 2 k × Config 2 l => mirrorPair i p.1 p.2)
      ({x | Positive i x} ×ˢ {y | Positive i y}) (chart (k+l)) :=
    fun _ hxy => Positive.pair hxy.1 hxy.2
  apply (Complex.continuous_ofReal.comp_continuousOn
    ((hd.continuous _ (Fin.append a b)).comp (continuous_mirrorPair i).continuousOn hs)).congr
  exact fun _ hxy => V.gram a b hxy.1 hxy.2

theorem continuous_of_gram {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {U : Set X} {F : X → H}
    (hc : ContinuousOn (fun p : X × X => ⟪F p.1,F p.2⟫_ℂ) (U ×ˢ U)) :
    ContinuousOn F U := by
  intro x hx
  have hc₁ : ContinuousOn (fun y => ⟪F y,F y⟫_ℂ) U :=
    hc.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ h => ⟨h,h⟩)
  have hc₂ : ContinuousOn (fun y => ⟪F y,F x⟫_ℂ) U :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,hx⟩)
  have hs : ContinuousOn (fun y => ‖F y - F x‖^2) U := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (((Complex.continuous_re.comp_continuousOn hc₁).sub (continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn hc₂))).add continuousOn_const)
  have hn : ContinuousOn (fun y => ‖F y - F x‖) U := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hs.sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_self,norm_zero] using (hn x hx).tendsto

theorem PointFamily.continuous (V : PointFamily h K) (hd : ChartDensity M K)
    (a : Fin k → Fin N) : ContinuousOn (V.vector k a) {x | Positive i x} :=
  continuous_of_gram (V.continuous_gram hd a a)

theorem continuous_config_angle (hij : i ≠ j) (x : Config 2 k) :
    Continuous (fun t => planeConfigRotation i j hij t x) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  have hc := Complex.continuous_re.comp ((continuous_apply b).comp
    ((differentiable_complexPlaneAction i j (fun u => (x a u : ℂ))).continuous.comp
      Complex.continuous_ofReal))
  simpa only [Function.comp_def,complexPlaneAction_ofReal hij,Complex.ofReal_re,
    planeConfigRotation,rotationConfigEquiv_apply] using hc

theorem positive_of_margin {x : Config 2 k} {γ : ℝ} (hγ : 0 < γ)
    (hx : AngularClusterMargin i γ x) : Positive i x :=
  ⟨fun p => hγ.trans_le (hx.1 p),(hx.strictMono hγ).injective⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
