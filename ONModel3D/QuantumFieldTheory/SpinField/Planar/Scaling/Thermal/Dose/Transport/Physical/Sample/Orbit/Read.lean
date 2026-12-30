module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Orbit.Transpose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Signal

/-! On both boundary planes the normalized and averaged sources
converge to the same physical orbit, evaluated at the corresponding
distance from the charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State)
open Transfer (plane)
open Positive.Opposite (reverse)
open Stiffness.Markov (upper lower reindex mirror)
open Mixing (average averaged wave_average wave_smul)
open Positive.Cross (wave Space Frame)
open Selection.Threshold (Fiber)
open Cone (Realizes)

variable {h p q : ℕ} {X Y : Observable} {c : ℝ}

open Cross.Turn (Fixed)
open Delete.Exterior (PointField PlaneLimit planeSignal radius_limit time_order)
open Mixing (pull average_near spin)

variable {ι : Type} {l : Filter ι} {N m : ι → ℕ} {P : Fiber}
    {A : Frame P l} {K : Family N Axial.width} {ξ : ℝ → P.E}
    {v : P.E} {s t d y : ℝ} {W : ℕ × ι → Observable}

local notation "λ₀" => Filter.curry (atTop : Filter ℕ) l
local notation "A₀" => Mixing.pull A (tendsto_snd.mono_left curry_le_prod : Tendsto Prod.snd λ₀ l)

theorem wave_limit (h : PlaneLimit A d K t v) (hf : Fixed A v)
    (hm : Tendsto (fun i => (m i:ℝ) / N i) l (𝓝 t)) :
    Realizes A₀ (fun z : ℕ × ι =>
      forecast (m z.2) (average (Axial.width z.1 ^ (-d) • Positive.sample K z.1 z.2))) v := by
  let X (z : ℕ × ι) := Axial.width z.1 ^ (-d) • Positive.sample K z.1 z.2
  have hv : Tendsto (fun z : ℕ × ι => dist (wave (m z.2) (X z)) (A.lift z.2 v)) λ₀ (𝓝 0) := by
    simpa only [X,wave_smul,planeSignal] using h m hm
  have ht : Tendsto Prod.snd λ₀ l := tendsto_snd.mono_left curry_le_prod
  refine (average_near hv (Tendsto.comp hf ht)).congr fun z => ?_
  rw [embed_forecast]
  rfl

theorem near_forecast (h : PointField A ξ d K) (hf : ∀ t, 0 < t → Fixed A (ξ t))
    (hn : Tendsto N l atTop) (ht : 0 < t)
    (hw : ∀ᶠ z in λ₀, ∀ σ, W z σ = Axial.width z.1 ^ (-d) * Positive.sample K z.1 z.2 σ)
    (hp : ∀ z σ, 0 ≤ W z σ) :
    Left A₀ (fun z => Thermal.Dose.Transport.Physical.Sample.Tilt.cut t (N z.2)) (average ∘ W) (ξ t) := by
  have he : ∀ᶠ z in λ₀, W z = Axial.width z.1 ^ (-d) • Positive.sample K z.1 z.2 :=
    hw.mono fun _ h => ContinuousMap.ext h
  refine ⟨.of_forall fun z => Mixing.average_nonneg (hp z),?_,?_⟩
  · have hm := (tendsto_nat_floor_mul_atTop _ ht).comp hn
    have hs : Tendsto Prod.snd λ₀ l := tendsto_snd.mono_left curry_le_prod
    filter_upwards [he,hs.eventually (hm.eventually_ge_atTop 1)] with z hz hk
    rw [Function.comp_apply,hz]
    refine Mixing.average_depends ?_
    exact fun _ _ h => congrArg ((Axial.width z.1 ^ (-d)) * ·) (Cross.below hk (K z.1 z.2) h)
  refine (wave_limit (h t ht) (hf t ht) (radius_limit hn ht)).congr' ?_
  filter_upwards [he] with z hz
  rw [Function.comp_apply,hz]
  rfl

theorem far_forecast (h : PointField A ξ d K) (hf : ∀ t, 0 < t → Fixed A (ξ t))
    (hn : Tendsto N l atTop) (ht : 0 < t) (hy : t < y)
    (hw : ∀ᶠ z in λ₀, ∀ σ, W z σ = y^(2*d) * Axial.shifted N K d y z.1 z.2 σ)
    (hp : ∀ z σ, 0 ≤ W z σ) :
    Right A₀ (fun z => Thermal.Dose.Transport.Physical.Sample.Tilt.cut t (N z.2)) (average ∘ W) (y^(2*d) • ξ (y-t)) := by
  let m (i : ι) := ⌊y*N i⌋₊
  have he : ∀ᶠ z in λ₀, W z = y^(2*d) • (Axial.width z.1 ^ (-d) •
      atTime (m z.2) (read _ (transpose (K z.1 z.2)))) :=
    hw.mono fun _ h => ContinuousMap.ext h
  obtain ⟨h₁,h₂⟩ := time_order hn (radius_limit hn ht) (radius_limit hn (ht.trans hy)) hy
  have hs : Tendsto Prod.snd λ₀ l := tendsto_snd.mono_left curry_le_prod
  refine ⟨.of_forall fun z => Mixing.average_nonneg (hp z),?_,?_⟩
  · filter_upwards [he,hs.eventually h₁] with z hz hk
    rw [Function.comp_apply,hz]
    refine Mixing.average_depends ?_
    have hh := time_upper (p := m z.2) (read_above (transpose (K z.1 z.2)))
    rw [add_zero] at hh
    intro σ τ h
    exact congrArg (y^(2*d) * ·) (congrArg (Axial.width z.1 ^ (-d) * ·)
      (hh fun v hv => h v (le_trans (Int.ofNat_le.mpr hk.le) hv)))
  have hr : ∀ᶠ z in λ₀, 1 ≤ size (Axial.width z.1) (N z.2) :=
    eventually_curry_iff.mpr (.of_forall fun k => (size_large (Axial.width_pos k) hn).eventually_ge_atTop 1)
  have hpos := sub_pos.mpr hy
  refine ((wave_limit (h _ hpos) (hf _ hpos) h₂).scale (y^(2*d))).congr' ?_
  filter_upwards [he,hs.eventually h₁,hr] with z hz hk hh
  rw [Function.comp_apply,hz,Thermal.Dose.Transport.Physical.Sample.Tilt.cut,embed_forecast,scale_average,scale_average,
    translate_average hh hk,map_smul,embed_forecast,scale_average]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
