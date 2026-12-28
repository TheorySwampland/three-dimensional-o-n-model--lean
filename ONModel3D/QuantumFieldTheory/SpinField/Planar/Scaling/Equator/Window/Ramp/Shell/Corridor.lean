module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Descent
import Mathlib.Tactic.Linarith

/-! The first and last eighths of a height shell serve as the two
auxiliary gaps. All previously admitted signals remain conditioned on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report


namespace Problem

variable {n B : ℕ} {M δ m : ℝ} (g : Problem n M δ m B)
    {ν : Channel.State} {d : Rate} {Z x : ℝ}

theorem unit_le : B ≤ g.R := by unfold R; rcases g.unit with h|h <;> rw [h] <;> omega

theorem unit_ge : g.R ≤ 2 * B :=
  Nat.mul_le_mul_right B (by have := g.unit; omega)

theorem interior (hb : 0 < B) : neighborhood (ball g.y g.R 2) ⊆ g.W := by
  have he : ⌊(2 : ℝ) * g.R⌋₊ = 2 * g.R := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Nat.floor_natCast (R := ℝ) (2 * g.R)
  rw [ball, he]
  apply (neighbor_ball _ _).trans
  exact map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ)
    (by have := g.unit_ge; omega))

def corridor (hδ : 0 < δ) (i : Fin n) : Gap g.y g.R ∅ where
  a := g.a i
  b := g.b i
  one := g.left_le hδ i
  lt := by linarith [g.layout.width i]
  two := by linarith [g.layout.last i]
  P := ball g.y g.R (g.a i)
  Q := g.W \ ball g.y g.R (g.b i)
  inside := Subset.refl _
  outside := sdiff_disjoint
  left_free := by simp
  right_free := by simp

theorem width_bound (hδ : 0 < δ) (i : Fin n) :
    δ ≤ (g.corridor hδ i).width := by
  change δ ≤ g.b i - g.a i
  linarith [g.layout.width i]

theorem side (hδ : 0 < δ) (i : Fin n) :
    (g.corridor hδ i).low ≤ g.low i ∧ g.high i ≤ (g.corridor hδ i).high := by
  change g.a i + (g.b i - g.a i) / 8 ≤ (2 * g.a i + g.b i) / 3 ∧
    (g.a i + 2 * g.b i) / 3 ≤ g.b i - (g.b i - g.a i) / 8
  constructor <;> linarith [g.layout.width i]


theorem bands (hδ : 0 < δ) (i : Fin n) :
    (g.corridor hδ i).left.band ⊆ g.leftBand i ∧
    (g.corridor hδ i).right.band ⊆ g.rightBand i :=
  ⟨sdiff_subset_sdiff (ball_mono (g.side hδ i).1) (Subset.refl _),
    sdiff_subset_sdiff (Subset.refl _) (ball_mono (g.side hδ i).2)⟩

theorem leftWing_subset (hδ : 0 < δ) (i : Fin n) :
    g.leftWing i ⊆ (g.corridor hδ i).left.Q := by
  intro z hz
  obtain ⟨hw, hn⟩ := mem_sdiff.mp hz
  by_cases h : z ∈ ball g.y g.R (g.b i)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨h, fun hh => hn (ball_mono (g.side hδ i).1 hh)⟩, by simp⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hw,h⟩)

theorem leftQ_local (hδ : 0 < δ) (i : Fin n) :
    (g.corridor hδ i).left.Q ⊆ g.W := by
  have h := (ball_mono (g.zones hδ i).2.2.2).trans g.last_in
  exact union_subset sdiff_subset (sdiff_subset.trans (sdiff_subset.trans h))

theorem rightWing_subset (hδ : 0 < δ) (i : Fin n) :
    g.rightWing i ⊆ (g.corridor hδ i).right.P :=
  fun _ h => mem_sdiff.mpr ⟨ball_mono (g.side hδ i).2 h, by simp⟩

/-- All old records covered by the same local plan estimates. -/
structure Setup (ν : Channel.State) (d : Rate) (Z x : ℝ) : Prop where
  state : IsFreeBoundaryState betaChi ν
  positive : 0 < B
  width : 0 < δ
  price : 72 * |betaChi| ≤ d.C
  large : d.H ≤ x
  above : Z ≤ x
  sides : (8 / δ) ^ d.p ≤ x
  size : (2*x) ^ (4*d.p) ≤ (B : ℝ)
  localPlan : ∀ k : ℕ, ∀ u ∈ cube (Fin n),
    Auxiliary.Splits g.μ (boxSum ν B) g.W (g.seen k u) g.y g.R d Z


namespace Setup

variable {g} (h : g.Setup ν d Z x)

include h

theorem choose (k : ℕ) {u : Fin n → ℝ} (hu : u ∈ cube (Fin n))
    (G : Gap g.y g.R ∅) (hq : G.Q ⊆ g.W) (hw : δ / 8 ≤ G.width) :
    (∃ Y : Panel, Y.Fits G.band ((2*x) ^ (32*d.p)) ∧ Disjoint (g.seen k u) Y.read ∧
      Auxiliary.error g.μ (boxSum ν B) g.W (g.seen k u) G Y ≤ d.limit x) ∧
    Auxiliary.price g.μ (boxSum ν B) g.W (g.seen k u) G G.Q ≤ d.C * (2*x) + d.limit x := by
  have hd := h.width
  have ht : 1 / G.width ≤ 8 / δ :=
    (div_le_div_iff₀ G.width_pos hd).mpr (by linarith)
  exact (h.localPlan k u hu).start (g.in_region h.positive) (g.interior h.positive)
    (g.seen_local k u) h.price (NonGaussian.Threshold.boxSum_pos h.state B)
    h.positive g.unit_le (μ := ν) le_rfl G hq h.large h.above
    ((pow_le_pow_left₀ (by have := G.width_pos; positivity) ht _).trans h.sides)
    (h.size.trans (Nat.cast_le.mpr g.unit_le))


theorem initial (hn : 0 < n) {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) :
    g.info (boxSum ν B) 0 u ≤ d.C * (2*x) + d.limit x := by
  let i : Fin n := ⟨0,hn⟩
  have he : g.radius 0 = g.a i := g.radius_start i
  have hd := h.width
  have hl := g.layout.first i
  have hr := g.layout.width i
  have ht := g.layout.last i
  let G : Gap g.y g.R ∅ := ⟨1, g.radius 0, le_rfl, by linarith, by linarith, g.P, g.outer 0,
    g.P_inside, sdiff_disjoint, by simp, by simp⟩
  exact (h.choose 0 hu G sdiff_subset (by change δ / 8 ≤ g.radius 0 - 1; linarith)).2


theorem auxiliary (i : Fin n) {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) :
    let G := g.corridor h.width i
    ∃ L R : Panel, L.Fits G.left.band ((2*x) ^ (32*d.p)) ∧
      R.Fits G.right.band ((2*x) ^ (32*d.p)) ∧
      Disjoint (g.seen (i.val + 1) u) L.read ∧ Disjoint (g.seen (i.val + 1) u) R.read ∧
      g.left (boxSum ν B) i u L ≤ d.limit x ∧ g.right (boxSum ν B) i u R ≤ d.limit x := by
  intro G
  have hw : δ / 8 ≤ G.width / 8 := by
    exact div_le_div_of_nonneg_right (g.width_bound h.width i) (by norm_num)
  obtain ⟨L, hL, h₁, el⟩ := (h.choose (i.val + 1) hu G.left (g.leftQ_local h.width i)
    (by rw [Gap.left_width]; exact hw)).1
  obtain ⟨R, hR, h₂, er⟩ := (h.choose (i.val + 1) hu G.right sdiff_subset
    (by rw [Gap.right_width]; exact hw)).1

  refine ⟨L, R, hL, hR, h₁, h₂, ?_, ?_⟩
  · have hp : g.P ⊆ G.left.P := g.P_inside.trans (ball_mono (g.left_le h.width i))
    exact ((submodular (g.resamples h.positive) (boxSum ν B)).cmi_mono
      (image_mono Sum.inl hp) (image_mono Sum.inl (g.leftWing_subset h.width i))
      (truth_disjoint G.left.apart)).trans el
  · have hq : g.outer (i.val + 1) ⊆ G.right.Q :=
      sdiff_subset_sdiff (Subset.refl _) (ball_mono (g.radius_after h.width i))
    exact ((submodular (g.resamples h.positive) (boxSum ν B)).cmi_mono
      (image_mono Sum.inl (g.rightWing_subset h.width i)) (image_mono Sum.inl hq)
      (truth_disjoint G.right.apart)).trans er

end Setup
end Problem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
