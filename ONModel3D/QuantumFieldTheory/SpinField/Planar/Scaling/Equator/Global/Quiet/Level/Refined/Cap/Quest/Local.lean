module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Chart.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The common coefficient is a limit of self-adjoint rows in every open enlargement, as small as desired. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest


open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores live mem_live live_algebra)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (FiniteInfo Apart anti)
open Cap.Window (Fixture Measurement ring read middle front innerForm)
open Cap.Reservoir (Charts)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {E T V : Set ℂ} {D : ι → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {x y z Ω : H} {B : VonNeumannAlgebra H} {U : Motion H}
    {f l : Finset (Finset ι) → ℝ}
    {K : Submodule ℂ H} {q κ a b s t C δ i o δ' i' o' : ℝ} {c : ℂ}

open scoped Classical
local notation "P" => placed (planeNet G.net) s
variable [TopologicalSpace.SeparableSpace H]
    {u : Cyclic B G.vacuum} {v : Cyclic B.commutant G.vacuum}

variable [K.HasOrthogonalProjection]

open Cap.Row (self)

def Approached (M : Set ℂ → VonNeumannAlgebra H) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (c : ℂ) (b : ℝ) (w : H) :=
  ∀ R > b, ∃ Z : ℕ → self (M (ball c R)),
    (∀ n, (Z n).val ∈ B) ∧
    Tendsto (fun n => K.starProjection (Quarter.test u v (Z n).val (Real.pi/2))) atTop (𝓝 w)

theorem local_limit (f : Charts P G.vacuum U K q)
    (m : State G y s) (hy : ‖y‖ = 1) (ho : Reading.Ordinary P y G.vacuum κ)
    (hd : Read.Dyadic.Detects P G.vacuum) (k : Rail.Rings P G.vacuum)
    (hK : Nest.Reduces u v K) (hc : Complete u v K) {w : H} (hw : Common P K u v κ t c b w)
    (ht : 0 < t) (ha : Select.Aligned κ t (ball c b))
    (hr : Window.Room P (envelope κ) B)
    (hj : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ i o, Pair P κ c b δ i o) :
    Approached P K u v c b w := by
  intro R hR
  obtain ⟨δ,⟨i,o,g⟩,hδ⟩ := (hj.and ((eventually_lt_nhds
    (div_pos (sub_pos.mpr hR) (by norm_num : (0:ℝ)<64))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  let L := min R (Cell.chartRadius κ - dist c 0)
  have hL : o < L := lt_min (by linarith only [hδ,g.right.2]) (by linarith only [g.cuts.room])
  have hl := (g.target.positive.trans g.cuts.upper).trans hL
  obtain ⟨_,_,_,_,_,_,_,⟨p⟩⟩ := f.all c L hl
  have hi : ball c L ⊆ envelope κ := fun z hz => mem_ball.mpr
    (by linarith only [dist_triangle z c 0,mem_ball.mp hz,show L ≤ Cell.chartRadius κ - dist c 0 from min_le_right ..])
  obtain ⟨_,Z,_,hZ⟩ := common_limit f m hy ho hd k hK hc hw ht ha g hL
    ((f.seamless.planar.isotone hi).trans hr.inside) p.base.cyclic p.base.dual
  have he : P (ball c L) ≤ P (ball c R) :=
    f.seamless.planar.isotone (ball_subset_ball (min_le_left ..))
  exact ⟨fun n => ⟨(Z n).val,he (Z n).property.1,(Z n).property.2⟩,fun n => (f.seamless.planar.isotone hi).trans hr.inside (Z n).property.1,hZ⟩

omit [TopologicalSpace.SeparableSpace H] in
theorem room (f : Seamless M) (hk : κ ∈ Ioo (1:ℝ) 2) :
    Window.Room M (envelope κ) (M (ball 0 6)) := by
  have h : Cell.chartRadius κ < 6 := by unfold Cell.chartRadius; linarith only [hk.2]
  refine ⟨f.planar.isotone (ball_subset_ball h.le),?_⟩
  filter_upwards [(eventually_lt_nhds (sub_pos.mpr h)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with s hs z hz
  have hn := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  exact f.planar.isotone fun v hv => mem_ball.mpr
    (by linarith only [dist_triangle v z 0,mem_ball.mp hv,hn,hs])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest
end
