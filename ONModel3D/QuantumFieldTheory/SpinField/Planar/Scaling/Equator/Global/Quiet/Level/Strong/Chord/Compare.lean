module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Normalize
import Mathlib.Tactic.Linarith

/-! The one-step comparison in the chord chart. A single bounded
monotone function covers all displays, and only two prices at the
opposite curvature remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord

open Biarc Set Real Metric
open Strong.Opening (exterior exterior_open frameCharge)
open Refined.Cell (Seam)
open Corner (Rotations)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {G : Ground H} {ξ : ℝ → H} {M : Set ℂ → VonNeumannAlgebra H}
    {D F Y Z : Set ℂ} {p u a l w c : ℝ} {f : Frame} {z : ℂ}

local notation "𝓜" => planeNet G.net

open Loop.Time
open Hinge (Increasing target zone reading)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join)

variable {τ : ℕ → ℝ} {V : Filter Light.Index} {R t B W T : ℝ}

def observer (p t : ℝ) :=
  Hinge.reserveSet (cap p) (domain p) (patch p 1 t) (patch p (-1) t)

def left (M : Set ℂ → VonNeumannAlgebra H) (p : ℝ) := Hinge.given M (cap p)

theorem shrunk (q : Lower.Source G τ V) (v : Vacuum x)
    (h : Mark p u z) (hz : ‖z‖ ≤ p/16)
    (hd : Hinge.Display (h.frame f) (-u) (16*p) w ((h.frame f).disk (16*p)) Y)
    (hs : Y ⊆ domain p) :
    frameCharge x 𝓜 (Hinge.arc (h.frame f) (-u)) ((h.frame f).disk (16*p)) Y ≤
      chargeAt x (𝓜 (cap p u))
        (join (𝓜 (cap p u)) (𝓜 (exterior (domain p)))) (𝓜 Y) := by
  have hi := contains_domain h f hz
  have h₀ : (0:ℂ) ∈ domain p :=
    mem_ball_zero_iff.mpr (by rw [norm_zero]; exact mul_pos (by norm_num) h.size.1)
  have hm : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have he := Hinge.restrict_box q v (Hinge.arc_open (h.frame f) (-u)) hd.frame
    ⟨0,hi (subset_closure h₀)⟩ (domain_open p)
    (Refined.Cell.disk hm 0 (show 0 < 4*p from mul_pos (by norm_num) h.size.1))
    (domain_bounded p) hi hd.disjoint hs
  rw [show Hinge.arc (h.frame f) (-u) ∩ domain p = cap p u by
    rw [h.arc_eq,inter_comm]; rfl] at he
  exact he

variable [TopologicalSpace.SeparableSpace H]

theorem compare (q : Lower.Source G τ V) (v : Vacuum (ξ T)) (g : Vacuum G.vacuum)
    (hc : ∀ W, IsOpen W → Set.Nonempty W → Cyclic (𝓜 W) G.vacuum)
    (hr : Rotations G ξ)
    (h : Fit p l w R t) (hu : u ∈ Hinge.zone) (hs : shift p W ∈ Ioc (0:ℝ) 1)
    (hi : Increasing (ξ T) (left 𝓜 p) (𝓜 (observer p t)) B)
    (he : DualAt 𝓜 (model p u R t)) (hc' : target (ξ T) 𝓜 l w (-u) c) :
    target (ξ T) 𝓜 (16*p) W u
      (Hinge.reading (ξ T) (left 𝓜 p) (𝓜 (observer p t)) (u+shift p W) -
        Hinge.reading (ξ T) (left 𝓜 p) (𝓜 (observer p t)) u + 2*c) := by
  obtain ⟨hn,hc'⟩ := hc'
  rw [neg_neg] at hc'
  have hq := sub_nonneg.mpr (hi.monotone v.unit (show u ≤ u+shift p W from le_add_of_nonneg_right hs.1.le))
  refine ⟨add_nonneg hq (mul_nonneg (by norm_num) hn),fun f F Y hY => ?_⟩
  let m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hu' := zone_angles hu
  obtain ⟨z,hz,h₀⟩ := middle h.size hu'
  have ha := hz.anchor f (by linarith only [h₀,short h.size])
  obtain ⟨e⟩ := Frame.move hr hY.anchor ha rfl
  have hl : 16*p ∈ Ioc (0:ℝ) (1/100) := by
    constructor <;> linarith only [h.size.1,h.size.2]
  obtain ⟨Z,hZ,hmove⟩ := hY.move m v.unit e (e.source T) hl ha
  obtain ⟨hd,hy⟩ := central_display hz h₀ hZ hu hs
  have hnear (z') (hh : z' ∈ Z) := central hz f h₀ (hZ.localizes hh)
  have hs' : Z ⊆ domain p := hy.trans (inter_subset_left.trans inter_subset_left)
  refine hmove.trans ((shrunk q v hz h₀ hZ hs').trans ?_)
  have hp := h.isolated q hr hu' (by norm_num : |(1:ℝ)| = 1) hnear he
  have hm := h.isolated q hr hu' (by norm_num : |(-1:ℝ)| = 1) hnear he
  rw [neg_neg] at hm
  exact Hinge.displayed_charge m v g hc hi hu ⟨hs.1.le,hs.2⟩ (cap_open _ _)
    (cap_seam m hr h.size _) (covered h.size hu') hp hm hZ.opened hd hs' hy hn
    (h.fee m hr hu' (by norm_num : |(1:ℝ)| = 1) f hc')
    (h.fee m hr hu' (by norm_num : |(-1:ℝ)| = 1) f hc')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Chord
end
