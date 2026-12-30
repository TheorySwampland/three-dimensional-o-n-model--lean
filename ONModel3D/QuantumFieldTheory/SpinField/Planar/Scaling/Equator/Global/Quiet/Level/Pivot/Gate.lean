module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Estimate
import Mathlib.Tactic.Linarith

/-! A cut need only agree with the condition in a narrow corridor.
Move the other parts of the condition to the measurements, according
to which side of the cut they lie on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Loop.Time
open Strong.Opening (open_matrix union_net exterior exterior_open east east_open west west_open
  inset inset_open Chart Endpoints endpointSum estimate)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {x : H}
    {D N U Z : Set ℂ} {φ d : ℂ → ℝ} {b K ε : ℝ}

local notation "𝓜" => planeNet G.net

structure Gate (D N U Z : Set ℂ) (φ : ℂ → ℝ) (b : ℝ) : Prop where
  part : D ⊆ N
  opened : IsOpen U
  observer : IsOpen Z
  disjoint : Disjoint N Z
  away : ∀ z ∈ Z, 120*b < φ z
  same : ∀ z ∈ U, 120*b < φ z → z ∈ N
  middle : ∀ z ∈ U, |φ z| ≤ 120*b → z ∈ D

theorem Gate.compare [TopologicalSpace.SeparableSpace H]
    (h : Gate D N U Z φ b) (m : Seamless 𝓜) (v : Vacuum x)
    (ho : IsOpen D) (hs : Seam 𝓜 (frontier D)) (hp : 0 < b) (hc : Continuous φ) :
    chargeAt x (𝓜 N) (𝓜 U) (𝓜 Z) ≤
      chargeAt x (𝓜 D) (join (𝓜 D) (𝓜 (east (exterior D) φ (120*b))))
        (𝓜 (west (exterior D) φ (120*b))) := by
  let A := east (exterior D) φ (120*b)
  let B := west (exterior D) φ (120*b)
  let E := east (U \ closure D) φ (120*b)
  have hz : Z ⊆ A := fun z h' =>
    ⟨fun hy => Set.disjoint_left.mp ((h.disjoint.mono_left h.part).closure_left h.observer) hy h',
      h.away z h'⟩
  have he : E ⊆ A := fun _ e => ⟨e.1.2,e.2⟩
  have ht : U \ closure D ⊆ E ∪ B := by
    intro z hu
    by_cases h' : 120*b < φ z
    · exact .inl ⟨hu,h'⟩
    exact .inr ⟨hu.2,lt_of_not_ge fun h'' =>
      hu.2 (subset_closure (h.middle _ hu.1 (abs_le.mpr ⟨h'',le_of_not_gt h'⟩)))⟩
  have hb := west_open (w := 120*b) (exterior_open D) hc
  have ha : Disjoint A B := Set.disjoint_left.mpr fun z h₁ h₂ => by
    linarith only [hp,show 120*b < φ z from h₁.2,show φ z < -(120*b) from h₂.2]
  have hd : Disjoint D B := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.1 (subset_closure h₁)
  refine Tip.Covers.bound ?_ v (m.planar.locality h.disjoint)
  refine ⟨open_matrix m.planar (planeNet_openLimit _) hb,
    (m.planar.locality hd).join_left (m.planar.locality ha),join (𝓜 D) (𝓜 E),
    le_join_left _ _,join_le.mpr ⟨m.planar.isotone h.part,
      m.planar.isotone (fun z e => h.same z e.1.1 e.2)⟩,?_,
    join_le.mpr ⟨join_mono le_rfl (m.planar.isotone he),
      (m.planar.isotone hz).trans (le_join_right _ _)⟩⟩
  rw [join_assoc]
  refine (split_edge m h.opened ho hs).trans (join_le.mpr ⟨?_,le_join_left _ _⟩)
  have hE : IsOpen E := east_open (h.opened.sdiff isClosed_closure) hc
  rw [← union_net m hE hb]
  exact (m.planar.isotone ht).trans (le_join_right _ _)

open Filter
open scoped Topology

theorem Gate.bound [TopologicalSpace.SeparableSpace H] {ι : Type*} [Fintype ι] {E : ℝ≥0∞}
    (h : Gate (inset d 0) N U Z φ b) (c : Chart 𝓜 d φ K b)
    (hs : Seam 𝓜 (frontier (inset d 0))) (q : Lower.Source G τ V) (v : Vacuum x)
    (g : Vacuum G.vacuum) (he : Strong.Estimates x 𝓜 K b ε)
    (hc : ∀ W, IsOpen W → Set.Nonempty W → Cyclic (𝓜 W) G.vacuum)
    (hε : 0 ≤ ε) (hcost : ∀ L : ℝ≥0∞, E < L → ∀ C : Set ℝ, C.Countable →
      ∃ᶠ s in 𝓝[>] (0 : ℝ), s ∉ C ∧ ∃ F Y : ι → Set ℂ, Endpoints 𝓜 d φ b s F Y ∧
        endpointSum x 𝓜 d φ b s F Y ≤ L) :
    chargeAt x (𝓜 N) (𝓜 U) (𝓜 Z) ≤ ENNReal.ofReal (3*ε) + E := by
  have ho := inset_open c.depth.continuous 0
  have hi (z : ℂ) (hz : z ∈ exterior (inset d 0)) : d z ≤ 0 :=
    le_of_not_gt fun h => hz (subset_closure h)
  exact (h.compare ⟨q.planar,q.circles⟩ v ho hs c.pos c.cut.continuous).trans
    (estimate c q v g he hc hε (east_open (exterior_open _) c.cut.continuous)
      (fun z hz => ⟨hi z hz.1,hz.2⟩) (fun z hz => ⟨hi z hz.1,hz.2⟩) hcost)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
