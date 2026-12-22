module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Sum

/-! Split on the unique first entrance in the parent partition before drawing the new wave coefficients. Regrouping the original window preserves its exact mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical
namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

abbrev Draw (Λ : Finset Site) := ↥Λ → List ↥Λ → Table → ℝ≥0∞

def afterCut (z : Stage Λ) (x : ↥Λ) (T : Finset ↥Λ)
    (F : z.Ticket x → ↥Λ → List ↥Λ → ℝ≥0∞) :=
  ∑' e : z.Ticket x, ∑ b ∈ T, ∑' v,
    F e b (e.val.2::v) * ordinary G 1 z.start b (e.word v)

theorem atCell_eq (f : z.Reading) (x : ↥Λ) (T : Finset ↥Λ)
    (F : z.Ticket x → ↥Λ → List ↥Λ → ℝ≥0∞)
    (h : ∀ e q, f x e q = row G q e.val.2 T (F e)) :
    z.atCell f x = z.afterCut x T F := by
  refine tsum_congr fun e => ?_
  simp_rw [h e,row]
  rw [arrival_sum G T 1 z.start _ _
    (F := fun b t => Bridge.tested G (t 0) e.val.2 b (F e b))
    (fun b => (Bridge.measurable_tested G _ _ _).comp (measurable_pi_apply 0))]
  exact Finset.sum_congr rfl fun _ _ => (arrival_tested G ..).symm

theorem Valid.hit (h : z.Valid) (hb : b ∈ z.parentSet x) : z.hit x b := by
  have he : tile z.s.v b.val = tile z.s.v x.val := (Finset.mem_filter.mp hb).2
  exact (enlarged_congr he).mp
    (enlarged_self ((by norm_num : (1:ℝ)/2 ≤ 8).trans h.large) _ _)

def cellLaw (z : Stage Λ) (Z : Draw Λ) (x : ↥Λ) :=
  ∑' e : z.Ticket x, ∑ b ∈ z.parentSet x, ∑' v,
    (∫⁻ ω, Z b (e.word v) ω ∂law) * ordinary G 1 z.start b (e.word v)

theorem Valid.split (h : z.Valid) (Z : Draw Λ) :
    total law z.ends (ordinary G 1 z.start) Z =
      ∑ i : ↥z.tiles, z.cellLaw Z (z.pick i) := by
  let F (b : ↥Λ) w := (∫⁻ ω, Z b w ω ∂law) * ordinary G 1 z.start b w
  have he := Finset.sum_fiberwise_of_maps_to (g := fun b : ↥Λ => tile z.s.v b.val)
    (s := z.ends) (t := z.tiles) (fun _ hb => Finset.mem_image_of_mem _ hb)
    (fun b => ∑' w, F b w)
  rw [← Finset.sum_attach,Finset.attach_eq_univ] at he
  refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [cellLaw,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  have hi : z.parentSet (z.pick i) =
      z.ends.filter (fun b => tile z.s.v b.val = i.val) := by
    simp only [parentSet,cell,pick_tile]
  rw [← hi]
  exact Finset.sum_congr rfl fun b hb => Cut.supported _
    (fun _ hw => ordinary_first G 1 (right_ne_zero_of_mul hw) (h.hit hb))

theorem start_at (z : Stage Λ) (x : ↥Λ) :
    z.atCell z.startRow x =
      z.afterCut x (z.parentSet x) (fun e _ _ => ∫⁻ ω, z.prior x e ω ∂law) := by
  refine atCell_eq _ _ _ _ fun e q => ?_
  simp only [startRow,row,Bridge.tested,Pi.one_apply,one_mul,Finset.mul_sum,ENNReal.tsum_mul_left]

theorem Valid.incoming (h : z.Valid) : z.incomingMass = z.sum z.startRow := by
  rw [incomingMass,h.split,sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [start_at]
  refine tsum_congr fun e => Finset.sum_congr rfl fun b hb => tsum_congr fun v => ?_
  simp_rw [h.before hb e v]

theorem Valid.pass_at (h : z.Valid) (x : ↥Λ) (j : ℕ) :
    z.atCell (z.passRow j) x = z.afterCut x ((z.layer x).panel Λ)
      (fun e b w => ∫⁻ ω, z.prior x e ω * (z.layer x).flag Subtype.val j ω b.val w ∂law) :=
  atCell_eq _ _ _ _ fun e q => h.pass_eq x e q j

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
