module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame
import Mathlib.Tactic.Linarith

/-! Assemble the three simultaneous exact dualities into a cut.
The choice of width is irrelevant to the endpoint estimates, since
one set of frames covers all possible cut widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening

open Set
open Refined.Cell (Seam)
open UniqueCFT.Entropy.Sweep (PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K b w h ε : ℝ} {D T A B : Set ℂ} {d φ : ℂ → ℝ}
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

open Loop.Time

variable [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {V : Filter Light.Index}
    {s : ℝ}

local notation "𝓜" => planeNet G.net

theorem Chart.deform (c : Chart 𝓜 d φ K b) (q : Lower.Source G τ V) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ s ∈ Ioo 0 b, s ∉ E → ∃ w ∈ Ioo (4*b) (8*b),
      Slit 𝓜 (inset d s) (enlarged d φ b s) φ (shifted d φ b s) K b w (50*b+s) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  obtain ⟨E,he,hu⟩ := chosen
    (U := fun s w => sides (inset d s) φ w)
    (R := fun s w => exterior (rest (shifted d φ b s) (fun z => |φ z|) w))
    (S := fun s w => exterior (unread (shifted d φ b s) (fun z => |φ z|) b w (50*b+s)))
    q (fun z => |φ z|) (show 4*b < 8*b by linarith only [c.pos])
    c.given_nested c.rest_nested c.unread_nested
  refine ⟨E,he,fun s hs hn => ?_⟩
  obtain ⟨w,hw,hr,hU,hR,hS⟩ := hu s hs hn
  refine ⟨w,hw,inset_open c.depth.continuous _,c.bounded.subset (inset_anti _ hs.1.le),
    inset_enlarged,?_,level_frontier m c.depth.continuous (c.rim _ hs),c.enlarged_rim m hs,
    c.seam _ ?_,c.cut,?_,?_,c.strip hs hw hr,hU,hR,hS⟩
  · ext z
    exact sub_pos.symm
  · constructor <;> linarith only [c.pos,hw.1,hw.2]
  · linarith only [c.pos,hw.1]
  exact fun z _ h => c.near z (by linarith only [h,c.pos,hw.1])

variable {ι : Type*} [Fintype ι]

def Endpoints (M : Set ℂ → VonNeumannAlgebra H) (d φ : ℂ → ℝ) (b s : ℝ)
    (F Y : ι → Set ℂ) : Prop :=
  Frames M (enlarged d φ b s \ closure (inset d s)) (enlarged d φ b s) F Y ∧
    ∀ z, s < d z → d z ≤ s+8*b → |φ z| ≤ 51*b → ∃ i, z ∈ Y i

def endpointSum (x : H) (M : Set ℂ → VonNeumannAlgebra H) (d φ : ℂ → ℝ) (b s : ℝ)
    (F Y : ι → Set ℂ) :=
  ∑ i, frameCharge x M (exterior (enlarged d φ b s)) (F i) (Y i)

theorem Chart.read (c : Chart 𝓜 d φ K b)
    (q : Lower.Source G τ V) (v : Vacuum x) (g : Vacuum G.vacuum) (he : Estimates x 𝓜 K b ε)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hε : 0 ≤ ε) (ha : ∀ z ∈ A, d z ≤ 0 ∧ 120*b < φ z)
    (hb : ∀ z ∈ B, d z ≤ 0 ∧ φ z < -(120*b)) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ s ∈ Ioo 0 b, s ∉ E → ∀ F Y : ι → Set ℂ,
      Endpoints 𝓜 d φ b s F Y →
      chargeAt x (𝓜 (inset d s)) (join (𝓜 (inset d s)) (𝓜 A)) (𝓜 B) ≤
        ENNReal.ofReal (3*ε) + endpointSum x 𝓜 d φ b s F Y := by
  obtain ⟨E,hE,hs⟩ := c.deform q
  refine ⟨E,hE,fun s hs' hn F Y p => ?_⟩
  obtain ⟨w,hw,hr⟩ := hs s hs' hn
  refine hr.ends ⟨q.planar,q.circles⟩ v g he hc hε
    (c.east hs' hw ha) (c.west hs' hw hb) p.1 ?_
  intro z hz hφ hd
  have hu : |φ z| ≤ 51*b := by linarith only [hφ,hs'.2]
  have hl := lt_max_iff.mp (show s < max (d z) (|φ z|-110*b) from hz)
  refine p.2 z (hl.resolve_right (by linarith only [hu,hs'.1,hs'.2])) ?_ hu
  have h₁ : d z ≤ total d φ b z := le_max_left _ _
  unfold shifted at hd
  linarith only [h₁,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
end
