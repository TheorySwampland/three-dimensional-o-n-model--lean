module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Extract

/-! A single measurable choice of refinement works simultaneously on a countable list of magnetic tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Filter MeasureTheory
open scoped Topology Classical
variable {X : Type} [MeasurableSpace X]

structure Refinement (X : Type) [MeasurableSpace X] where
  seq : ℕ → X → ℕ
  measured : ∀ n, Measurable (seq n)
  above : ∀ n x, n ≤ seq n x

namespace Refinement

def start (X : Type) [MeasurableSpace X] : Refinement X :=
  ⟨fun n _ => n,fun _ => measurable_const,fun _ _ => le_rfl⟩

def refineBy (a b : Refinement X) : Refinement X where
  seq n x := a.seq (b.seq n x) x
  measured n := by
    have h : Measurable fun p : X × ℕ => a.seq p.2 p.1 :=
      measurable_from_prod_countable_left fun k => a.measured k
    exact h.comp (measurable_id.prodMk (b.measured n))
  above n x := (b.above n x).trans (a.above _ x)

variable (f : ℕ → ℕ → X → ℝ) (hf : ∀ i n, Measurable (f i n))
    (hb : ∀ x i, ∃ C : ℝ, ∀ n, |f i n x| ≤ C)

include hf hb in
theorem select (i : ℕ) (a : Refinement X) :
    ∃ (b : Refinement X) (g : X → ℝ), Measurable g ∧
    ∀ x, Tendsto (fun n => f i ((a.refineBy b).seq n x) x) atTop (𝓝 (g x)) := by
  obtain ⟨b,g,hm,hg,hb',hh⟩ := extract_one
    (fun n => sampled (hf i) (a.measured n)) (fun x => by
      obtain ⟨C,hC⟩ := hb x i
      exact ⟨C,fun _ => hC _⟩)
  exact ⟨⟨b,hm,hb'⟩,g,hg,hh⟩

def stage : ℕ → Refinement X
  | 0 => start X
  | n+1 =>
    let a := stage n
    a.refineBy (select f hf hb n a).choose

theorem stage_sub (i j : ℕ) (h : i ≤ j) (x : X) (n : ℕ) :
    ∃ k ≥ n, (stage f hf hb j).seq n x = (stage f hf hb i).seq k x := by
  induction j, h using Nat.le_induction generalizing n with
  | base => exact ⟨n,le_rfl,rfl⟩
  | succ j _ ih =>
    let b := (select f hf hb j (stage f hf hb j)).choose
    obtain ⟨k,hk,he⟩ := ih (b.seq n x)
    exact ⟨k,(b.above n x).trans hk,he⟩

include hf hb in
theorem diagonal : ∃ a : Refinement X, ∀ i, ∃ g : X → ℝ, Measurable g ∧
    ∀ x, Tendsto (fun n => f i (a.seq n x) x) atTop (𝓝 (g x)) := by
  refine ⟨⟨fun n => (stage f hf hb n).seq n,fun n => (stage f hf hb n).measured n,
    fun n => (stage f hf hb n).above n⟩,fun i => ?_⟩
  obtain ⟨g,hg,ht⟩ := (select f hf hb i (stage f hf hb i)).choose_spec
  refine ⟨g,hg,fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (ht x) ε hε)
  filter_upwards [eventually_ge_atTop (i+1),eventually_ge_atTop N] with n hn hn'
  obtain ⟨k,hk,he⟩ := stage_sub f hf hb _ _ hn x n
  rw [he]
  exact hN k (hn'.trans hk)

end Refinement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
