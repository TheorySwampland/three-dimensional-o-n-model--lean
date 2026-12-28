module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Successive observations in the two finite-volume corridors.
Before a shell is traversed, its true outer wing still contains every
site in the moving part of that shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report

open Stress.Fixed.Construction.Mesh.Height.Minimum (mem_cube)
open scoped Classical

structure Problem (n : ℕ) (M δ m : ℝ) (B : ℕ) where
  y : Site
  σ : Channel.Field
  q : ℕ
  unit : q = 1 ∨ q = 2
  L : ℝ
  lower : m ≤ L
  upper : L ≤ m ^ 3
  P : Finset Site
  Q : Finset Site
  J : Finset Site
  S : Finset Site
  pin : P ⊆ move y (box (q * B))
  out : Disjoint Q (move y (box ⌊(8:ℝ) / 5 * (q * B : ℕ)⌋₊))
  qin : Q ⊆ move y (box (7 * B))
  jin : J ⊆ move y (box (7 * B))
  rect : ∃ K : Finset (Site × Site), K.card ≤ 343 ∧ J = K.biUnion Layer.rect
  sin : S ⊆ move y (box (7 * B))
  a : Fin n → ℝ
  b : Fin n → ℝ
  d : Site → Fin n → ℝ
  Y : (Fin n → ℝ) → Panel
  layout : Layout δ a b
  motion : Motion M L y (q * B) a b S d Y

variable {n B : ℕ} {M δ m : ℝ}

theorem update_mem {u : Fin n → ℝ} (hu : u ∈ cube (Fin n))
    (i : Fin n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Function.update u i t ∈ cube (Fin n) := by
  apply mem_cube.mpr
  intro j
  by_cases h : j = i
  · simpa [h] using ht
  · simpa [h] using mem_cube.mp hu j

namespace Problem

variable (g : Problem n M δ m B)

def W := move g.y (box (7 * B))
def μ : Channel.State := volumeLaw betaChi (move g.y (box (20 * B))) 0 g.σ
def R := g.q * B

def ring (i : Fin n) := g.S.filter (fun z => InBand g.y g.R (g.a i) (g.b i) z)

def passed (k : ℕ) := g.S.filter fun z => ∀ i : Fin n, k ≤ i.val →
  ¬ InBand g.y g.R (g.a i) (g.b i) z

def panel (k : ℕ) (u : Fin n → ℝ) : Panel := ⟨g.passed k, (g.Y u).weight⟩

def seen (k : ℕ) (u : Fin n → ℝ) : Finset Label := truth g.J ∪ (g.panel k u).read

def radius (k : ℕ) := if h : k < n then g.a ⟨k,h⟩ else 8 / 5

def outer (k : ℕ) := g.W \ ball g.y g.R (g.radius k)

def low (i : Fin n) := (2 * g.a i + g.b i) / 3
def high (i : Fin n) := (g.a i + 2 * g.b i) / 3

def leftWing (i : Fin n) := g.W \ ball g.y g.R (g.low i)
def rightWing (i : Fin n) := ball g.y g.R (g.high i)

def leftBand (i : Fin n) := ball g.y g.R (g.low i) \ ball g.y g.R (g.a i)
def rightBand (i : Fin n) := ball g.y g.R (g.b i) \ g.rightWing i
def center (i : Fin n) := g.rightWing i \ ball g.y g.R (g.low i)

theorem resamples (hB : 0 < B) : ResamplesWindow betaChi g.W g.μ := by
  have he : neighborhood g.W ⊆ move g.y (box (20 * B)) :=
    (neighbor_ball g.y (7 * B)).trans
      (map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega)))
  intro F
  exact integral_resample_of_interior betaChi he 0 g.σ (observe F)

theorem last_in : ball g.y g.R (8 / 5) ⊆ g.W := by
  have hs : g.R ≤ 2 * B := Nat.mul_le_mul_right B (by have := g.unit; omega)
  have h : ⌊(8:ℝ) / 5 * g.R⌋₊ ≤ 7 * B :=
    Nat.floor_le_of_le (by
      have he : (g.R : ℝ) ≤ 2 * B := by exact_mod_cast hs
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) B])
  exact map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) h)

theorem P_inside : g.P ⊆ ball g.y g.R 1 := by
  simpa only [ball, one_mul, Nat.floor_natCast, R] using g.pin

theorem P_local : g.P ⊆ g.W :=
  g.P_inside.trans ((ball_mono (by norm_num : (1:ℝ) ≤ 8 / 5)).trans g.last_in)

theorem end_outer : g.Q ⊆ g.outer n := by
  have hr : g.radius n = 8 / 5 := by simp [radius]
  rw [outer, hr]
  intro x hx
  exact mem_sdiff.mpr ⟨g.qin hx, disjoint_left.mp g.out hx⟩

theorem end_seen {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) :
    g.seen n u = truth g.J ∪ (g.Y u).read := by
  have he : g.passed n = g.S :=
    filter_true_of_mem fun _ _ i hi => (not_le.mpr i.isLt hi).elim
  simp only [seen, panel, Panel.read, he, g.motion.support u hu]

theorem left_le (hδ : 0 < δ) (i : Fin n) : 1 ≤ g.a i := by
  linarith [g.layout.first i]

theorem zones (hδ : 0 < δ) (i : Fin n) :
    g.a i ≤ g.low i ∧ g.low i ≤ g.high i ∧ g.high i ≤ g.b i ∧ g.b i ≤ 8 / 5 := by
  unfold low high
  have := g.layout.width i
  have hh := g.layout.last i
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem radius_start (i : Fin n) : g.radius i.val = g.a i := by simp [radius, i.isLt]

theorem radius_after (hδ : 0 < δ) (i : Fin n) : g.b i ≤ g.radius (i.val + 1) := by
  unfold radius
  split
  · exact g.layout.order _ _ (Nat.lt_succ_self i.val)
  · exact (g.zones hδ i).2.2.2

theorem mem (z : Site) {x : ℝ} (hx : 0 ≤ x) :
    z ∈ ball g.y g.R x ↔ ‖z - g.y‖ ≤ x * g.R := by
  have h := mem_move (Λ := box ⌊x * g.R⌋₊) g.y (z - g.y)
  rw [show g.y + (z - g.y) = z by abel] at h
  have he := mul_nonneg hx (Nat.cast_nonneg (α := ℝ) g.R)
  rw [ball, h, Critical.mem_box_norm, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _),
    pi_norm_le_iff_of_nonneg he]
  apply forall_congr'
  intro i
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    Nat.cast_le, Nat.le_floor_iff he]

theorem middle_seen (hδ : 0 < δ) (i : Fin n) : g.center i ⊆ g.ring i := by
  intro z hz
  obtain ⟨ha, hb, hc, _⟩ := g.zones hδ i
  obtain ⟨hl, hu⟩ := mem_sdiff.mp hz
  have hn : 0 ≤ g.low i := by linarith [g.left_le hδ i]
  have hlow := lt_of_not_ge (mt (g.mem z hn).mpr hu)
  have hup := (g.mem z (hn.trans hb)).mp hl
  have hs := g.motion.lower i z ⟨hlow, hup⟩
  exact mem_filter.mpr ⟨hs.1,
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans_lt hlow,
    hup.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))⟩

theorem ring_outer (hδ : 0 < δ) (i : Fin n) : g.ring i ⊆ g.outer i.val := by
  intro z hz
  obtain ⟨hs,ht,_⟩ := mem_filter.mp hz
  rw [outer, g.radius_start]
  exact mem_sdiff.mpr ⟨g.sin hs, fun h => ht.not_ge
    ((g.mem z (by linarith [g.left_le hδ i])).mp h)⟩

theorem cost_order (hδ : 0 < δ) (i : Fin n) :
    Disjoint g.P (g.outer i.val) ∧ Disjoint g.P (g.leftWing i) ∧
    Disjoint (g.outer (i.val + 1)) (g.rightWing i) := by
  obtain ⟨ha,_,hc,_⟩ := g.zones hδ i
  rw [outer, g.radius_start]
  exact ⟨disjoint_sdiff.mono_left (g.P_inside.trans (ball_mono (g.left_le hδ i))),
    disjoint_sdiff.mono_left (g.P_inside.trans (ball_mono ((g.left_le hδ i).trans ha))),
    sdiff_disjoint.mono_right (ball_mono (hc.trans (g.radius_after hδ i)))⟩

theorem center_left (hδ : 0 < δ) (i : Fin n) : g.center i ⊆ g.leftWing i := by
  obtain ⟨_,_,hc,hd⟩ := g.zones hδ i
  exact sdiff_subset_sdiff ((ball_mono (hc.trans hd)).trans g.last_in) (Subset.refl _)

theorem next_left (hδ : 0 < δ) (i : Fin n) :
    g.outer (i.val + 1) ⊆ g.leftWing i := by
  obtain ⟨_,hb,hc,_⟩ := g.zones hδ i
  exact sdiff_subset_sdiff (Subset.refl _) (ball_mono (hb.trans (hc.trans (g.radius_after hδ i))))

theorem left_subset (hδ : 0 < δ) (i : Fin n) : g.leftBand i ⊆ g.rightWing i :=
  sdiff_subset.trans (ball_mono (g.zones hδ i).2.1)

theorem separated (hδ : 0 < δ) (i : Fin n) : Disjoint (g.leftBand i) (g.rightBand i) :=
  disjoint_sdiff.mono_left (g.left_subset hδ i)

theorem extend (i : Fin n) :
    g.passed (i.val + 1) = g.passed i.val ∪ g.ring i := by
  ext z
  simp only [passed, ring, mem_filter, mem_union]
  constructor
  · rintro ⟨hz, hu⟩
    by_cases h : InBand g.y g.R (g.a i) (g.b i) z
    · exact Or.inr ⟨hz,h⟩
    refine Or.inl ⟨hz, fun j hj => ?_⟩
    rcases eq_or_lt_of_le hj with e|h'
    · rwa [← Fin.ext e]
    · exact hu j h'
  · rintro (⟨hz,hu⟩|⟨hz,hw⟩)
    · exact ⟨hz, fun j hj => hu j (Nat.le_of_succ_le hj)⟩
    refine ⟨hz, fun j hj h' => ?_⟩
    have he := mul_le_mul_of_nonneg_right (g.layout.order i j hj) (Nat.cast_nonneg (α := ℝ) g.R)
    exact h'.1.not_ge (hw.2.trans he)

/-- The old panel is literally unchanged when the new coordinate
moves. This allows the one-step budget to be integrated at fixed past. -/
theorem past {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) (i : Fin n)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    g.seen i.val (Function.update u i t) = g.seen i.val u := by
  refine congrArg (truth g.J ∪ ·) (image_congr ?_)
  intro z hz
  have h : z ∈ g.passed i.val := hz
  obtain ⟨hs,hb⟩ := mem_filter.mp h
  have he := g.motion.affine u hu i t ht z hs
  rw [g.motion.fixed _ hs i (hb i le_rfl), mul_zero, add_zero] at he
  exact congrArg (fun v => (Sum.inr (z, v) : Label)) he

def current (i : Fin n) (u : Fin n → ℝ) : Panel := ⟨g.ring i, (g.Y u).weight⟩

theorem next (i : Fin n) (u : Fin n → ℝ) :
    g.seen (i.val + 1) u = g.seen i.val u ∪ (g.current i u).read := by
  simp only [seen, panel, current, Panel.read, g.extend i, image_union, union_assoc]

theorem seen_local (k : ℕ) (u : Fin n → ℝ) : sites (g.seen k u) ⊆ g.W := by
  rw [seen, sites_union, sites_truth, sites_read]
  exact union_subset g.jin ((filter_subset _ _).trans g.sin)

end Problem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
