module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Action

/-! Read the genuine near source at the first plane after the
lattice and point-width limits. Quarter averaging preserves this
measurement when the physical rotation preserves heat and charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame)
open Detection.Mixing (borel Priced Tested Projection)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {K : Family N Detection.Positive.Axial.width}
    {d b B y s : ℝ} {ξ : ℝ → P.E} {T : ℝ → P.E →L[ℝ] P.E}
open Detection.Mixing (spin Action PositivePlane Order SimpleBottom Observed averaged)
open Detection.Positive.Cross (wave inner_move)

variable {C : Frame P l} {χ : P.Charge} {v : P.E} {Q : ℝ × ℕ × ι → Wall.Pair}
    {U : P.E →L[ℝ] P.E}

def SourceField (C : Frame P l) (ξ : ℝ → P.E) (N : ι → ℕ)
    (Q : ℝ × ℕ × ι → Wall.Pair) : Prop :=
  ∀ t > (0:ℝ), ∀ p : ι → ℕ, Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t) →
    Tendsto (fun z : ℝ × ℕ × ι => dist (wave (p z.2.2) (Q z).X)
      (C.lift z.2.2 (ξ t))) (limits l atTop) (𝓝 0)

theorem PointField.source (h : PointField C ξ d K)
    (hx : Detection.Positive.Represents l atTop Detection.Positive.Axial.width d (sample K) Q) :
    SourceField C ξ N Q := by
  intro t ht p hp
  have hf : Tendsto Prod.snd (limits l atTop) ((atTop : Filter ℕ).curry l) :=
    tendsto_snd.mono_left curry_le_prod
  refine ((h t ht p hp).comp hf).congr' ?_
  filter_upwards [hx] with z hz
  have he : (Q z).X = (Detection.Positive.Axial.width z.2.1)^(-d) • sample K z.2.1 z.2.2 :=
    ContinuousMap.ext hz
  dsimp only [Function.comp_apply,planeSignal]
  rw [he,Detection.Mixing.wave_smul]

theorem leaf : Tendsto (fun z : ℝ × ℕ × ι => z.2.2) (limits l atTop) l := by
  have hf : Tendsto Prod.snd (limits l atTop) ((atTop : Filter ℕ).curry l) :=
    tendsto_snd.mono_left curry_le_prod
  exact (tendsto_snd.mono_left curry_le_prod).comp hf

theorem SourceField.averaged (h : SourceField C ξ N Q)
    (hi : ∀ t > (0:ℝ), Tendsto (fun i => dist (spin (C.lift i (ξ t))) (C.lift i (ξ t)))
      l (𝓝 0)) :
    SourceField C ξ N (fun z => Detection.Mixing.averaged (Q z)) :=
  fun t ht p hp => Detection.Mixing.average_near (h t ht p hp) ((hi t ht).comp leaf)

theorem Motion.invariant [CompleteSpace P.E] [l.NeBot] (S : Motion P)
    (h : Action C U) (hp : PositivePlane C) (ho : Order P χ) (hs : SimpleBottom P χ)
    (he : ∀ x, U (P.heat x) = P.heat (U x))
    (hc : ∀ x, U (P.project χ x) = P.project χ (U x))
    (hd : ∀ t > (0:ℝ), ∀ x, U (S.L t x) = S.L t (U x))
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun i => dist (spin (C.lift i (S.orbit d (P.ground χ) t)))
      (C.lift i (S.orbit d (P.ground χ) t))) l (𝓝 0) := by
  have hv := h (S.orbit d (P.ground χ) t)
  rw [show U (S.orbit d (P.ground χ) t) = S.orbit d (P.ground χ) t by
    rw [orbit,map_smul,hd t ht,h.ground hp ho hs he hc]] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
