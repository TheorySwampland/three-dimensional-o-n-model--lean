module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A total charge bound for the central taper gives the full
integrated estimate, down to arbitrarily small widths, with the
same uniform coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Real Set Filter MeasureTheory StatisticalMechanics
open Corner (Circles Rotations)
open NonGaussian (betaChi)
open Hinge (reading target Increasing Sweep)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {T Δ L : ℝ}

local notation "𝓜" => planeNet G.net

def Prices (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ τ ∈ Ioo (0:ℝ) 1, ∀ᶠ T : ℝ in atTop,
    let m := T^(1/(3-Δ))
    let b := m^(-τ)
    Terminal (ξ T) (planeNet G.net) (L*(m*b)^36)

variable [TopologicalSpace.SeparableSpace H] {t : ℕ → ℝ} {V : Filter Light.Index}
    {U : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem sweep (q : Lower.Source G t V) (g : Vacuum G.vacuum)
    (hr : Rotations G ξ) (hc : ∀ W, IsOpen W → Set.Nonempty W → Cyclic (𝓜 W) G.vacuum)
    (v : Vacuum (ξ T)) (hL : 0 < L) (h : Terminal (ξ T) 𝓜 L) :
    Sweep (target (ξ T) 𝓜) ratio depth limit (8192*L) := by
  refine ⟨scale,by positivity,?_⟩
  intro l s hs
  obtain ⟨p,rfl⟩ : ∃ p : ℝ, l = 16*p := ⟨l/16,by ring⟩
  have hp := small_param hs
  obtain ⟨R,hR,r,ht,hd⟩ := model_dual q hp (hole_small hs)
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hg : Increasing (ξ T) (left 𝓜 p) (𝓜 (observer p r)) (L*s^16) :=
    (family m hr hp).increasing m v (by positivity) (h p hp s hs.one r ht)
  have hu := shift_param hs
  refine ⟨Hinge.reading (ξ T) (left 𝓜 p) (𝓜 (observer p r)),L*s^16,
    shift p (Hinge.width (16*p) s),hg.monotone v.unit,fun _ => ENNReal.toReal_nonneg,
    hg.price v.unit,hu.1.le,(price_eq hp s L).le,?_⟩
  rw [smaller]
  filter_upwards [hd] with u hd' hz c h'
  exact compare q v g hc hr (parameters hs hR ht) hz hu hg (hd' hz) h'

omit [TopologicalSpace.SeparableSpace H] in
theorem cyclic (q : Lower.Source G t V) (hc : Circles G)
    (A : Set ℂ) (ha : IsOpen A) (hne : A.Nonempty) : Cyclic (𝓜 A) G.vacuum := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp ha z hz
  obtain ⟨hh,_⟩ := hc z r hr
  have hw : Cyclic (𝓜 (Metric.ball z r)) G.vacuum := hh.1
  exact hw.mono (q.planar.isotone hi)

theorem Prices.integrated [V.NeBot] (h : Prices G ξ F Δ)
    (q : Lower.Source G t V) (g : Vacuum G.vacuum) (hc : Circles G) (hr : Rotations G ξ)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U)
    (hv : ∀ T, Vacuum (ξ T))
    (hb : ∃ B, 1 ≤ B ∧ Hinge.AxialBound G (1/200) B)
    (hp : ∀ᶠ T in atTop, ∃ A, Read.SlitPrepared (𝓜 (Metric.ball 0 1)) G.vacuum (ξ T) A) :
    Hinge.Integrated G ξ F Δ := by
  obtain ⟨B,hB,hb⟩ := hb
  obtain ⟨L,hL,h⟩ := h
  refine Hinge.integrated (ρ := ratio) (show 0 < limit by norm_num [limit])
    (show 0 < depth by norm_num [depth]) (show 0 < 8192*L from by positivity) ?_
  intro τ hτ
  filter_upwards [h τ hτ,hp,eventually_gt_atTop 0] with T hT hp' hpos
  obtain ⟨A,ha⟩ := hp'
  intro m b
  have hm : 0 < m := Real.rpow_pos_of_pos hpos _
  have hbp : 0 < b := Real.rpow_pos_of_pos hm _
  have hh : 0 < L*(m*b)^36 := by positivity
  have hs : limit ≤ 1/200 := by norm_num [limit]
  refine ⟨?_,Hinge.reserve q hc hr hν ht hV
    (fun f a l w ha hl => hb f a l w ha ⟨hl.1,hl.2.trans hs⟩)
    (zero_le_one.trans hB) hs ha (hv T).unit⟩
  rw [mul_assoc]
  exact sweep q g hr (cyclic q hc) (hv T) hh hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end
