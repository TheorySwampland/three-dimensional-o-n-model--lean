module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Closure
import Mathlib.Tactic.Linarith

/-! A signed cut through the given region. The two sides of its
complement are the left and right measurements. After dividing the
given region into two sides and the slit, only the three prescribed
seams have to be removed. -/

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

def east (D : Set ℂ) (φ : ℂ → ℝ) (w : ℝ) := D ∩ {z | w < φ z}
def west (D : Set ℂ) (φ : ℂ → ℝ) (w : ℝ) := D ∩ {z | φ z < -w}
def center (D : Set ℂ) (φ : ℂ → ℝ) (w : ℝ) := D ∩ {z | |φ z| < w}
def sides (D : Set ℂ) (φ : ℂ → ℝ) (w : ℝ) := D ∩ {z | w < |φ z|}

structure Slit (M : Set ℂ → VonNeumannAlgebra H) (D T : Set ℂ) (φ d : ℂ → ℝ)
    (K b w h : ℝ) : Prop where
  opened : IsOpen D
  bounded : Bornology.IsBounded D
  subset : D ⊆ T
  depth : T = {z | 0 < d z}
  cond : Seam M (frontier D)
  rim : Seam M (frontier T)
  seam : Seam M {z | |φ z| = w}
  signed : LipschitzWith 1 φ
  margin : b ≤ w
  near : ∀ z ∈ T, φ z ≤ -w → ‖z‖ ≤ K
  strip : Strip (T \ closure D) d (fun z => |φ z|) K b w h
  split : DualAt M (sides D φ w)
  first : DualAt M (exterior (rest d (fun z => |φ z|) w))
  last : DualAt M (exterior (unread d (fun z => |φ z|) b w h))

theorem east_open (hd : IsOpen D) (hf : Continuous φ) : IsOpen (east D φ w) :=
  hd.inter (isOpen_lt continuous_const hf)

theorem west_open (hd : IsOpen D) (hf : Continuous φ) : IsOpen (west D φ w) :=
  hd.inter (isOpen_lt hf continuous_const)

theorem center_open (hd : IsOpen D) (hf : Continuous φ) : IsOpen (center D φ w) :=
  hd.inter (isOpen_lt hf.abs continuous_const)

theorem sides_open (hd : IsOpen D) (hf : Continuous φ) : IsOpen (sides D φ w) :=
  hd.inter (isOpen_lt continuous_const hf.abs)

theorem sides_eq : sides D φ w = east D φ w ∪ west D φ w := by
  ext z
  simp only [sides,east,west,mem_inter_iff,mem_union,mem_ofPred_eq]
  rw [← not_le,abs_le]
  constructor
  · rintro ⟨hz,h⟩
    rcases lt_or_ge (φ z) (-w) with ha|ha
    · exact .inr ⟨hz,ha⟩
    exact .inl ⟨hz,lt_of_not_ge fun hb => h ⟨ha,hb⟩⟩
  rintro (⟨hz,ha⟩|⟨hz,ha⟩)
  · exact ⟨hz,fun he => ha.not_ge he.2⟩
  exact ⟨hz,fun he => ha.not_ge he.1⟩

namespace Slit

variable (s : Slit M D T φ d K b w h)
include s

theorem opened_total : IsOpen T := by
  rw [s.depth]
  exact isOpen_lt continuous_const s.strip.depth.continuous

theorem opened_arms : IsOpen (T \ closure D) :=
  s.opened_total.sdiff isClosed_closure

theorem arms : sides (T \ closure D) φ w = T \ closure D :=
  Subset.antisymm inter_subset_left fun z hz => ⟨hz,show w < |φ z| by
    linarith only [s.strip.gap,s.strip.pos,show h < |φ z| from s.strip.away _ hz]⟩

theorem strip_le : center D φ w ⊆ exterior (rest d (fun z => |φ z|) w) :=
  fun _ hz => below_cut s.signed.continuous.abs hz.2

theorem outside_le : exterior T ⊆ exterior (rest d (fun z => |φ z|) w) :=
  compl_subset_compl.mpr (closure_mono fun _ hz => by rw [s.depth]; exact hz.1)

end Slit

local notation "𝓜" => planeNet G.net

theorem union_net (m : Seamless 𝓜) (ha : IsOpen A) (hb : IsOpen B) :
    𝓜 (A ∪ B) = join (𝓜 A) (𝓜 B) :=
  le_antisymm (Refined.Table.two_open m ha hb) (join_le.mpr
    ⟨m.planar.isotone subset_union_left,m.planar.isotone subset_union_right⟩)

theorem sides_net (m : Seamless 𝓜) (hd : IsOpen D) (hf : Continuous φ) :
    𝓜 (sides D φ w) = join (𝓜 (east D φ w)) (𝓜 (west D φ w)) := by
  rw [sides_eq,union_net m (east_open hd hf) (west_open hd hf)]

theorem Slit.given (s : Slit 𝓜 D T φ d K b w h) (m : Seamless 𝓜) :
    𝓜 D = join (𝓜 (sides D φ w)) (𝓜 (center D φ w)) := by
  rw [← union_net m (sides_open s.opened s.signed.continuous)
    (center_open s.opened s.signed.continuous)]
  refine le_antisymm ?_ (m.planar.isotone (union_subset inter_subset_left inter_subset_left))
  rw [s.seam.unbounded m s.opened]
  refine m.planar.isotone fun z hz => ?_
  rcases lt_or_gt_of_ne (show |φ z| ≠ w from hz.2) with hl|hr
  · exact .inr ⟨hz.1,hl⟩
  exact .inl ⟨hz.1,hr⟩

theorem Slit.cover (s : Slit 𝓜 D T φ d K b w h) (m : Seamless 𝓜) :
    𝓜 (exterior (sides D φ w)) ≤
      join (join (𝓜 (exterior T)) (𝓜 (T \ closure D))) (𝓜 (center D φ w)) := by
  rw [← union_net m (exterior_open _) s.opened_arms,
    ← union_net m ((exterior_open _).union s.opened_arms) (center_open s.opened s.signed.continuous),
    ((s.cond.union s.rim).union s.seam).unbounded m (exterior_open _)]
  refine m.planar.isotone fun z hz => ?_
  by_cases hT : z ∈ closure T
  · have ht : z ∈ T := interior_subset (by_contra fun h => hz.2 (.inl (.inr ⟨hT,h⟩)))
    by_cases hD : z ∈ closure D
    · have hd : z ∈ D := interior_subset (by_contra fun h => hz.2 (.inl (.inl ⟨hD,h⟩)))
      refine .inr ⟨hd,show |φ z| < w from lt_of_not_ge ?_⟩
      intro h
      have ne : |φ z| ≠ w := fun he => hz.2 (.inr he)
      exact hz.1 (subset_closure ⟨hd,lt_of_le_of_ne h (Ne.symm ne)⟩)
    exact .inl (.inr ⟨ht,hD⟩)
  exact .inl (.inl hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
end
