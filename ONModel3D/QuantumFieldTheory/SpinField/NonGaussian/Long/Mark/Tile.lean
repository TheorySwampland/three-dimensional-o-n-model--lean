module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Group

/-! The endpoint estimate on one small tile uses its actual magnetic lower bound at the residual radius table. The dyadic comparison is made only for the time unit. -/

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
open Relative (points block duration duration_pos)
open Relative.Probe (frame points_in lifted_points)
open NearLeg (width width_pos)
open Local (corner mem_block tile_near)
open scoped Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℕ}
    {Λ : Finset Site} {q r : ↥Λ → ℝ} {a d g : ↥Λ} {ρ M : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

structure Inner (p : Layer) (q : ↥Λ → ℝ) : Prop where
  zero : (0:Site) ∈ Λ
  volume : frame p.anchor p.s.v ⊆ Λ
  nonneg : 0 ≤ q
  upper : q ≤ 1
  clean : ∀ i ∈ p.panel Λ, q i = 1

structure Protected (p : Layer) (c : ℝ) (B u t j : ℕ) : Prop where
  valid : p.Valid
  small : c ≤ 1
  pos : 0 < c
  drift : 3100*p.drift ≤ c/16
  depth : j ≤ p.k
  gap : 120*p.size j ≤ c*p.size t
  available : u ≤ p.index t
  width : 16*(B:ℝ) ≤ c*2^u

theorem Protected.unseen (h : p.Protected c B u t j) (hq : p.Inner q)
    (hb : p.near j b) (hg : g ∈ p.shell Λ c t ω b) :
    q g = 1 ∧ ¬p.safe j ω b g.val := by
  have he := in_shell.mp hg
  have hl : 16 * dist g.val g.val ≤ c * p.size t := by
    rw [dist_self,mul_zero]
    exact mul_nonneg h.pos.le (p.size_pos _).le
  exact ⟨hq.clean _ (in_panel.mpr (he.in_frame h.small hl hb)),
    he.forbidden h.valid h.pos h.small h.drift h.depth h.gap hb hl⟩

theorem Protected.block (h : p.Protected c B u t j)
    (hν : IsFreeBoundaryState betaChi ν) (hB : Shrink ν B) (hq : p.Inner q)
    (hb : p.near j b) (hg : g ∈ p.shell Λ c t ω b)
    (hr : 0 ≤ r) (hu : ∀ i : ↥Λ, ¬p.safe j ω b i.val → r i = q i) :
    let W := Relative.block (corner (p.index t-u) g.val) (p.index t-u)
    W ⊆ Λ ∧ Relative.Pristine ν r (observedSites Λ W) := by
  intro W
  have he := in_shell.mp hg
  have hΩ : region g.val (B*2^(p.index t-u)) ⊆ Λ := fun z hz =>
    hq.volume (he.halo h.small hb h.available h.width hz).1
  have hh : 1 ≤ B := le_trans (by decide) hB.1
  have hclean (z : ↥Λ) (hz : z.val-g.val ∈ box (B*2^(p.index t-u))) : r z = 1 := by
    obtain ⟨hi,_,_,hl⟩ := he.halo h.small hb h.available h.width (mem_region.mpr hz)
    have hm := he.forbidden h.valid h.pos h.small h.drift h.depth h.gap hb hl
    exact (hu _ hm).trans (hq.clean _ (in_panel.mpr hi))
  refine ⟨fun z hz => hΩ (tile_region hh (mem_block.mp hz)),
    hB.pristine hν (by positivity) hΩ hr hclean ?_⟩
  intro z hz
  exact mem_region.mp (Local.block_in _ _ ((mem_observedSites ..).mp hz))

def Rate (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ M : ℝ) :=
  ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {S : Finset ↥Λ} {o i},
    (0:Site) ∈ Λ → 0 ≤ q → q ≤ 1 → Relative.Pristine ν q S → points S = Relative.block o i →
    ∀ b : ↥Λ, (∀ y ∈ S, (2:ℝ)^i ≤ dist b.val y.val) → ∀ a : ↥Λ,
    Trial.markMass (freeGraph betaChi_pos.le Λ) q a {b} S ≤
      M * width ν ρ i * ∑ z ∈ S, response (freeGraph betaChi_pos.le Λ) q a z

theorem rate (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ M : ℝ, 0 < M ∧ Rate ν ρ M := by
  obtain ⟨A,hA,ha⟩ := Relative.far_sum hν hρ hρ'
  refine ⟨A,hA,?_⟩
  intro Ω q S o i h0 hq hu hp hs b hb a
  simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using
    ha h0 hq hu hp hs (T := {b}) (by simpa only [Finset.mem_singleton,forall_eq] using hb) a

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
