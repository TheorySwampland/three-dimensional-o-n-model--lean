module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Average
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Transfer

/-! Spend a single normalized shell mark to change the endpoint after the first entrance. The replacement stays in the parent panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}
variable {c : ℝ}

open Bridge Bridge.Prediction Threshold
open Relative (points duration duration_pos)
open Relative.Probe (frame points_in lifted_points)
open NearLeg (width width_pos)
open Local (corner mem_block tile_near)
open scoped Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℕ}
    {Λ : Finset Site} {q r : ↥Λ → ℝ} {a d g : ↥Λ} {ρ M : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

theorem Protected.transfer (h : p.Protected c B u t j)
    (hν : IsFreeBoundaryState betaChi ν) (hB : Shrink ν B) (hq : p.Inner q)
    (hb : p.near j d.val) (hn : 0 ≤ r) (hr : r ≤ q)
    (hu : ∀ i : ↥Λ, ¬p.safe j ω d.val i.val → r i = q i)
    (hM : 0 < M) (hrate : Rate ν ρ M) (a : ↥Λ) :
    Trial.markMass G r a {d} (p.shell Λ c t ω d.val) ≤
      M * NearLeg.width ν ρ (p.index t-u) * ∑ z ∈ p.close Λ t d.val, response G r a z := by
  have hh : 1 ≤ B := le_trans (by decide) hB.1
  refine Relative.group_bound (n := p.index t-u) a d hn
    (mul_pos hM (width_pos hν ..)).le ?_ ?_
  · exact fun _ hg _ hz =>
      ((in_shell.mp hg).tile h.small hb h.available h.width hh hz).1
  intro g hg
  obtain ⟨hΩ,hW⟩ := h.block hν hB hq hb hg hn hu
  exact hrate hq.zero hn (hr.trans hq.upper) hW (lifted_points hΩ) d
    (fun z hz => ((in_shell.mp hg).tile h.small hb h.available h.width hh
      (mem_block.mp ((mem_observedSites ..).mp hz))).2) a

def shiftCost (M ρ : ℝ) (u : ℕ) := M * ((2:ℝ)^u)^ρ

theorem shiftCost_pos (hM : 0 < M) (ρ : ℝ) (u : ℕ) :
    0 < shiftCost M ρ u := mul_pos hM (by positivity)

def marked (p : Layer) (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ c : ℝ)
    (t : ℕ) (ω : Table) (d : ↥Λ) (z : ↥Λ → ℝ) :=
  ENNReal.ofReal (Marked.unitTime (p.shell Λ c t ω d.val) (duration ν ρ (p.index t)) z)

theorem Protected.move (h : p.Protected c B u t j)
    (hν : IsFreeBoundaryState betaChi ν) (hB : Shrink ν B) (hq : p.Inner q)
    (hb : p.near j d.val) (hρ : 0 ≤ ρ) (hM : 0 < M) (hrate : Rate ν ρ M)
    (ω : Table) (a : ↥Λ) :
    Marked.screened G q a {d} (p.marked ν ρ c t ω d)
        (p.hit j d.val ∘ Subtype.val) (p.safe j ω d.val ∘ Subtype.val) ≤
      ENNReal.ofReal (shiftCost M ρ u / p.size t^3) *
        Marked.screened G q a (p.close Λ t d.val) 1
          (p.hit j d.val ∘ Subtype.val) (p.safe j ω d.val ∘ Subtype.val) := by
  have hs := p.size_pos t
  refine Marked.change_end G hq.nonneg hq.upper a {d} (p.close Λ t d.val)
    (p.shell Λ c t ω d.val) _ _ (fun _ hg => h.unseen hq hb hg)
    (duration_pos hν _ _) (div_nonneg (shiftCost_pos hM _ _).le (by positivity)) ?_
  intro i _ r hn hr hu
  rw [div_le_iff₀ (duration_pos hν ..)]
  refine (h.transfer hν hB hq hb hn hr (fun z hz => hu z (.inr hz)) hM hrate i).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Relative.width_shift hν hρ (p.index t) u) hM.le)
    (Finset.sum_nonneg fun _ _ => response_nonneg G r i _)).trans_eq ?_
  rw [duration,show (2:ℝ)^p.index t = p.size t from rfl,shiftCost]
  field_simp

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
