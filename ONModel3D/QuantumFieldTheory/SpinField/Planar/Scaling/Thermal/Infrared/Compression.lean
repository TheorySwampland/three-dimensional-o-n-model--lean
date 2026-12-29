module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression.Panel

/-! A compact panel is fitted on each heated row with the same dimension
and coefficient bound. Both tests read only the original support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression

open Length.Return (Active)
open Collision (State)
open Planar.Recovery (location)
open Planar.Recovery.Block.Compression (cover width embed intensity intensity_pos)
open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open scoped Topology
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report
open White.Predict (Coord vector)
open Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

variable {ν : ℕ → State} {D : Set (Point 2)} {a : ℕ → Spacing}
    {A : ℕ → Set Site} {Tests : ℕ → (Ω → ℝ) → Prop}
    {z : ℕ → Spacing} {B : ℝ}

theorem approximation (hν : ∀ i, Active (ν i)) (ha : Vanishing a)
    (hp : Price ν a) (hw : Weak ν a) (hr : Rows ν a)
    (hB : 0 < B) (hb : ∀ᶠ i : ℕ in atTop,
      Critical.amplitude (ν i) (meshRadius (a i)) ≤ B * (a i).val ^ 3 * (z i).val)
    (hs : Moving.Noisy ν D a A Tests) : Moving.Approximation ν D z a A Tests := by
  intro d hd
  obtain ⟨U,M,hu,hD,hM,hY⟩ := hs _ (half_pos hd)
  obtain ⟨K,hK,hcover⟩ := cover hu
  have hT := intensity_pos hK hM
  obtain ⟨m,H,hH,hG⟩ := fit ha hp hw hr hK hT (half_pos hd)
  let C := intensity K M * Real.sqrt (27*H) * B
  have hC : 0 < C := by unfold C; positivity
  refine ⟨U,m,C,White.noise,hu,hD,hC,White.noise_ac,?_⟩
  filter_upwards [hb,hG,hY] with i hi hg hy
  obtain ⟨Y,hy₀,hy₁,hy₂⟩ := hy
  have h : Y.support ⊆ box (width K (a i)) :=
    Finset.coe_subset.mp (hy₀.trans (hcover _))
  obtain ⟨G,hfit⟩ := hg (Set.range (embed hK h))
  obtain ⟨W,_,hW⟩ := sample (hν i) hT hH hK h hy₀ (z i) hi G
  intro F hF
  obtain ⟨Z,q,hZ,hp',hq,hq'⟩ := hy₂ F hF
  obtain ⟨f,hf',he⟩ := thin (hν i) hK h hM hy₁ G hfit W hW hq
  have hg := (Gaussian.smooth_test hq).comp
    (White.Predict.continuous_vector (Recovery.Panel.mass (ν i) (a i)) Y).measurable
  refine ⟨Z,W,f,hZ,hp',hf',?_⟩
  exact (Recovery.Prediction.triangle (hZ.integrable (ν i).toMeasure) (hg.integrable (ν i).toMeasure)
    ((W.test (noise := White.noise) hf').integrable (ν i).toMeasure)).trans
      ((add_le_add hq' he).trans_eq (add_halves d))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression
end
