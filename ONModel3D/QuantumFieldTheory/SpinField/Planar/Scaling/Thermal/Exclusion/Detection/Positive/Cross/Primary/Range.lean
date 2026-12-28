module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Field

/-! A positive point wave has an exact radial preimage at every
observation time. Apply the exterior bound on each fixed width,
then pass to the point limit on its dense family of tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber)
open Mixing (Priced Tested borel_wave wave_smul factor_pos)
open Delete.Exterior (Near limits Motion System PlaneLimit planeSignal radius_limit)
open ContinuousLinearMap (adjoint)

variable {ι : Type*} {l : Filter ι} {N p r : ι → ℕ} {K : Family N Axial.width}
  {P : Fiber} [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {x : P.E}
  {Q : ℝ × ℕ × ι → Wall.Pair} {d s t b W : ℝ} {J : ℕ}

def point (d : ℝ) (K : Family N Axial.width) (j : ℕ) (i : ι) : Wall.Observable :=
  Axial.width j ^ (-d) • sample K j i

theorem price (hx : Represents l atTop Axial.width d (sample K) Q)
    (ho : Near (limits l atTop) (fun z => N z.2.2) Q d) (hs : 0 < s) :
    ∃ W > (0:ℝ), ∀ᶠ j : ℕ in atTop,
      Priced l (fun i => ⌊s*N i⌋₊) (fun i => point d K j i) W := by
  obtain ⟨B,hB,hb⟩ := ho
  obtain ⟨y,hy⟩ := (eventually_curry_iff.mp (hx.and (hb s hs))).exists
  refine ⟨B/s^d,by positivity,?_⟩
  filter_upwards [eventually_curry_iff.mp hy] with j hj
  filter_upwards [hj] with i hi
  have he : (Q (y,j,i)).X = point d K j i := ContinuousMap.ext hi.1
  have hh := hi.2
  rw [he] at hh
  exact ⟨.of_continuous (point d K j i).continuous,hh⟩

theorem plane [l.NeBot] (h : Tested A (G.terminal t) r p b) (hb : 0 < b)
    (ht : 0 < t) (hw : 0 < W)
    (hc : ∀ᶠ j : ℕ in atTop, Priced l r (fun i => point d K j i) W)
    (hx : Tendsto (fun z : ℕ × ι => dist (planeSignal d K p z) (A.lift z.2 x))
      (atTop.curry l) (𝓝 0)) :
    ∃ y : P.E, ‖y‖ ≤ b*W ∧ G.terminal t y = x := by
  obtain ⟨Z,hZ,hf⟩ := h
  have : ((atTop : Filter ℕ).curry l).NeBot := by
    constructor
    intro he
    have hu : ∀ᶠ _ in (atTop : Filter ℕ).curry l, False := by simp [he]
    obtain ⟨_,hu⟩ := (eventually_curry_iff.mp hu).exists
    exact hu.exists.choose_spec
  have hs : Tendsto Prod.snd ((atTop : Filter ℕ).curry l) l :=
    tendsto_snd.mono_left curry_le_prod
  refine Mixing.recover (G.terminal_injective ht) (mul_pos hb hw).le hZ fun z hz =>
    le_of_forall_pos_le_add fun ε hε => ?_
  have hi : Tendsto (fun u : ℕ × ι => ⟪planeSignal d K p u,A.lift u.2 z⟫_ℝ)
      (atTop.curry l) (𝓝 ⟪x,z⟫_ℝ) :=
    inner_move ((A.product x z).comp hs) hx ((A.norm z).comp hs)
  refine le_of_tendsto hi.abs (eventually_curry_iff.mpr ?_)
  filter_upwards [hc] with j hj
  filter_upwards [hf _ _ hw hj z hz ε hε] with i h₁
  rw [borel_wave,point,wave_smul] at h₁
  exact h₁

theorem range [l.NeBot] (h : System A G N J b) (hn : Tendsto N l atTop)
    (hx : Represents l atTop Axial.width d (sample K) Q)
    (ho : Near (limits l atTop) (fun z => N z.2.2) Q d)
    (ht : 0 < t) (hv : PlaneLimit A d K t x) :
    ∃ y : P.E, G.terminal t y = x := by
  let s := t / Mixing.factor J
  have hs : 0 < s := div_pos ht (factor_pos J)
  have he : Mixing.factor J * s = t := mul_div_cancel₀ _ (factor_pos J).ne'
  obtain ⟨W,hw,hc⟩ := price hx ho hs
  have hp := radius_limit hn ht
  have hb := h.exterior s hs _ (radius_limit hn hs) (fun i => ⌊t*N i⌋₊) (by rwa [he])
  rw [he] at hb
  obtain ⟨y,_,hy⟩ := plane hb h.price ht hw hc (hv _ hp)
  exact ⟨y,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary
end
