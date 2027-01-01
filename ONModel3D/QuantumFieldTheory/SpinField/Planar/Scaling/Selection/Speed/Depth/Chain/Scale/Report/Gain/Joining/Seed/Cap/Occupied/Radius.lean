module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Initial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use the actual norm of the activity in the pressure layer. Both
the scalar and the centered column charge shrink by the same factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure Spherical.Pressure.Space
open Spherical.Projection (Canvas)
open Real (exp)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ} {ι : V →L[ℝ] ↥(c.space ℂ G)}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F : Gas g.Item}
    {r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J}
    {B : ℝ} {s : r.Sizing id d (D*(5*R)) B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {v : Space.Vacuum g c a ι d N D} {p : Space.Vacuum.Parameters (g := g) N D R C L}
    {b : Space.Label v p s E P} {z : ↥(c.space ℂ G)} {u θ : ℝ} {j K : ℕ}

local notation "α" => Space.scalar c a z
local notation "β" => D*(5*R)

theorem restricted (v : Space.Vacuum g c a ι d N D)
    (p : Space.Vacuum.Parameters (g := g) N D R C L)
    (ht : θ ≤ 1) (hz : ‖z‖ ≤ 5*R*θ) :
    Local g.G g.S id N d ((β)*θ) (α) := by
  have hw := (v.field p).small 0 (by rw [norm_zero]; exact mul_nonneg (by norm_num) p.radius.le)
  refine ⟨hw.contact,hw.size,?_,?_⟩
  · intro x
    have h := mul_le_mul_of_nonneg_right ht
      (mul_nonneg v.nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) p.radius.le))
    rw [one_mul] at h
    rw [mul_comm θ] at h
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h zero_le_two)
      (Nat.cast_nonneg _)).trans (p.contact x)
  intro x
  conv_lhs => rw [← v.live]
  refine (Space.root a v.nonneg v.priced z x).trans ?_
  rw [mul_assoc D]
  exact mul_le_mul_of_nonneg_left hz v.nonneg

theorem centered (b : Space.Label v p s E P)
    (ht : 0 ≤ θ) (hz : ‖z‖ ≤ 5*R*θ) (x : g.X) :
    ∑ i ∈ g.S with x ∈ id i, Space.mass c b.Y a b.unit z i * exp (2*(d i : ℝ)) ≤ s.C*θ := by
  conv_lhs => rw [← v.live]
  refine (Space.mass_bound b.Y b.unit b.nonneg v.nonneg b.read v.priced z x).trans ?_
  refine (mul_le_mul_of_nonneg_left hz
    (add_nonneg b.nonneg (mul_nonneg v.nonneg (norm_nonneg _)))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right b.center ht

theorem scaled (b : Space.Label v p s E P)
    (ht : θ ∈ Set.Icc (0:ℝ) 1) (hz : ‖z‖ ≤ 5*R*θ) (x : g.X) :
    ∑ i ∈ atoms g.G g.S with x ∈ region id i,
      s.R * b.w z i * exp (2*(degree d i:ℝ)) ≤ (s.R * (s.C + 4*(β)))*θ := by
  refine le_trans ?_ (le_of_eq (by ring :
    s.R*(s.C*θ+4*((β)*θ)) = (s.R * (s.C + 4*(β)))*θ))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Fusion.charge (restricted v p ht.2 hz) (v.field p).separate (centered b ht.1 hz) x) s.positive)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => mul_assoc _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! Shrink the support norm before the first contact sum. The fixed
children estimate then gives the desired quarter decay on both grids. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure Spherical.Pressure.Space
open Spherical.Projection (Canvas)
open Real (exp)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ} {ι : V →L[ℝ] ↥(c.space ℂ G)}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F : Gas g.Item}
    {r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J}
    {B : ℝ} {s : r.Sizing id d (D*(5*R)) B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {v : Space.Vacuum g c a ι d N D} {p : Space.Vacuum.Parameters (g := g) N D R C L}
    {b : Space.Label v p s E P} {z : ↥(c.space ℂ G)} {u θ : ℝ} {j K : ℕ}

local notation "α" => Space.scalar c a z
local notation "β" => D*(5*R)

omit [Fintype g.X] in
theorem children (s : r.Sizing id d (D*(5*R)) B) (ht : 0 ≤ θ)
    (hu : B*θ ≤ u) (y : h.X) :
    ∃ t : Finset g.X, (∀ x, s.parent x = y → x ∈ t) ∧
      t.card * (s.R * (s.C*θ + 4*((β)*θ))) ≤ u := by
  obtain ⟨t,hy,hb⟩ := s.children y
  exact ⟨t,hy,le_trans (by ring : _ = (t.card * (s.R * (s.C + 4*(β))))*θ).le
    ((mul_le_mul_of_nonneg_right hb ht).trans hu)⟩

omit [Fintype g.X] in
theorem site_bound (s : r.Sizing id d (D*(5*R)) B)
    (ht : 0 ≤ θ) (hu : B*θ ≤ u) (x : g.X) : (s.R * (s.C + 4*(β)))*θ ≤ u := by
  obtain ⟨t,hy,hb⟩ := s.children (s.parent x)
  have hh : (1:ℝ) ≤ t.card := Nat.one_le_cast.mpr (card_pos.mpr ⟨x,hy x rfl⟩)
  have he : (s.R * (s.C + 4*(β))) ≤ B := by
    rcases le_total (s.R * (s.C + 4*(β))) 0 with h₀|h₀
    · exact h₀.trans s.lower
    exact (le_mul_of_one_le_left h₀ hh).trans hb
  exact (mul_le_mul_of_nonneg_right he ht).trans hu

def share (j : ℕ) (u : ℝ) := u/2*(1/4)^j

theorem share_nonneg (hu : 0 ≤ u) (j : ℕ) : 0 ≤ share j u := by
  unfold share
  positivity

theorem share_upper (hu : 0 ≤ u) (j : ℕ) : share j u ≤ u/2 :=
  mul_le_of_le_one_right (div_nonneg hu zero_le_two) (pow_le_one₀ (by norm_num) (by norm_num))

theorem allowance (b : Space.Label v p s E P)
    (hu : 0 ≤ u) (hb : u ≤ 2*B) (ht : θ ∈ Set.Icc (0:ℝ) 1)
    (hz : ‖z‖ ≤ 5*R*θ) (hj : B*θ ≤ share j u) :
    Budget F (atoms g.G g.S) (projected id s.parent) (degree d) (fun i => s.R * b.w z i) (share j u) := by
  have hh : share j u ≤ B := (share_upper hu _).trans (by linarith only [hb])
  refine Fusion.budget (restricted v p ht.2 hz) (v.field p).separate
    (fun _ => norm_nonneg _) (centered b ht.1 hz)
    s.R s.positive (children s ht.1 hj) s.contact ?_ (share_nonneg hu j)
      (hh.trans (by linarith only [s.upper]))
  exact fun x => (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans (s.nearby x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
