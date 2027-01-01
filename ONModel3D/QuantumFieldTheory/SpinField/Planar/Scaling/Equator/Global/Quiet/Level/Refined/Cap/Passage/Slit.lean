module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A transverse slit yields continuity at a fixed member of a mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Read (SlitBound slit_prepared)
open Level.Read.Mix (gain direction norm_direction)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {X : ℕ → H} {P Q R B E L A : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {s t C u : ℝ}

variable [TopologicalSpace.SeparableSpace H]
    {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {N S T V : Set ℂ} {c p : ℂ} {b d r : ℝ}
local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

theorem slit (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hN : IsOpen N) (hS : IsOpen S) (hs : S ⊆ closedBall c (d/4)) (hd : 0 < d)
    (he : Disjoint N S) (ha : Nonempty (Transverse.Crossing N c d))
    (hb : 0 < r) (hi : ball c (2*d) ⊆ ball p r) (hx : E ≤ (M₀ (ball c d)).commutant)
    (hP : Approximable (M₀ N)) (hE : Approximable E)
    (hA : Apart (M₀ N) E) (h : Stream (M₀ (ball p r)) G.vacuum X x C) :
    Charge (M₀ N) (join (M₀ N) E) (M₀ S) X x := by
  obtain ⟨f⟩ := ha
  obtain ⟨b,⟨g⟩⟩ := Read.Cut.chart hN f
  let β := min (1 / (1000*(1+g.cross.C))) (g.cross.margin/(1000*d))
  have hp := g.cross.pos
  have hm := g.cross.thin.1
  have hβ : 0 < β := by unfold β; positivity
  have h₁ : 1000*β*(1+g.cross.C) ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<1000*(1+g.cross.C))).mp
      (show β ≤ _ from min_le_left _ _)
    linarith only [hh]
  have h₂ : 1000*β*d ≤ g.cross.margin := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<1000*d)).mp
      (show β ≤ _ from min_le_right _ _)
    linarith only [hh]
  obtain ⟨C',_,hb'⟩ := hr β hβ f.points.card
  let : Nontrivial H := ⟨x,0,norm_ne_zero_iff.mp (h.unit.trans_ne one_ne_zero)⟩
  have ht := hb' N c d b g h₁ h₂ S _ hS hs he isOpen_ball (Read.Price.dual_disk m hc p hb) hi
  have h₃ := Strong.Opening.separate_frame m hN isOpen_ball (Refined.Cell.disk m c g.size)
  have hQ := join_le.mpr ⟨h₃,hx.trans (le_join_right _ _)⟩
  exact h.charge (interval ht (m.planar.isotone inter_subset_left) hQ hP
    (hP.join_of_apart hE hA) (le_join_left ..))

theorem geometry (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (g : Geometry N S T c d) (hd : 0 < d)
    (h : Stream (M₀ (ball c (2*d))) G.vacuum X x C) :
    Charge (M₀ N) (join (M₀ N) (M₀ T)) (M₀ S) X x :=
  slit m hc hr g.open_base g.open_left g.inner hd g.left g.across (mul_pos two_pos hd)
    Subset.rfl (m.planar.locality (disjoint_compl_left.mono g.outer ball_subset_closedBall))
    (m.planar.matrix N g.open_base g.bounded_base) (m.planar.matrix T g.open_right g.bounded_right)
    (m.planar.locality g.right) h

open scoped Pointwise

theorem scaled (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hs : 0 < s) (g : Geometry N S T c d) (hd : 0 < d)
    (h : Stream (W (ball c (2*d))) G.vacuum X x C) :
    Charge (W N) (join (W N) (W T)) (W S) X x := by
  have he : W (ball c (2*d)) = M₀ (ball (s • c) (2*(s*d))) := by
    change M₀ (s • ball c (2*d)) = _
    rw [smul_ball hs.ne',Real.norm_of_nonneg hs.le,mul_left_comm]
  rw [he] at h
  exact geometry m hc hr (g.scale hs) (mul_pos hs hd) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
