module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Aligned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose increasing discounts below the forcing discount and reserve a time and shell margin for each measured coefficient table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

section

open Filter
open scoped Topology

structure Weights (k : ℕ) (γ η : ℝ) where
  rate : ℕ → ℝ
  base : rate 0 = γ
  grows : ∀ i, rate i < rate (i+1)
  interval : ∀ i, rate i ∈ Set.Ioo (0:ℝ) 1
  room : ∀ i, rate i < η
  pays : ∀ i, 1/2 < rate i ^ k

variable {k : ℕ} {γ η : ℝ}

def middle (γ η : ℝ) : ℕ → ℝ
  | 0 => γ
  | i+1 => (middle γ η i + η)/2

theorem weights (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioo γ 1)
    (hk : 1/2 < γ^k) : Nonempty (Weights k γ η) := by
  have h (i : ℕ) : γ ≤ middle γ η i ∧ middle γ η i < η := by
    induction i with
    | zero => exact ⟨le_rfl,hη.1⟩
    | succ i ih =>
      rw [middle]
      constructor <;> linarith only [ih.1,ih.2]
  refine ⟨middle γ η,rfl,?_,fun i => ⟨hγ.1.trans_le (h i).1,(h i).2.trans hη.2⟩,
    fun i => (h i).2,fun i => hk.trans_le (pow_le_pow_left₀ hγ.1.le (h i).1 k)⟩
  intro i
  rw [middle]
  linarith only [(h i).2]

namespace Weights

variable (r : Weights k γ η)

theorem monotone : Monotone r.rate := (strictMono_nat_of_lt_succ r.grows).monotone

theorem le (i : ℕ) : γ ≤ r.rate i := r.base.ge.trans (r.monotone (Nat.zero_le i))

theorem select (i : ℕ) :
    (∃ ρ ∈ Set.Ioo (0:ℝ) 1, r.rate i < ρ*r.rate (i+1)) ∧
    (∃ σ ∈ Set.Ioo (0:ℝ) 1, 1/2 < σ*r.rate (i+1)^k) :=
  discounts (r.interval i).1 (r.pays i) (r.grows i)

end Weights

end

section

open Filter Asymptotics Meet Network Resolve Selection.Path Selection.Path.Series
open Move
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {P X D E : Type} [MeasurableSpace P] [Fintype P] [DiscreteMeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k d n : ℕ}
    {γ η ρ σ C : ℝ} {T : Line.Trace X P} {A : Family ℕ X (Table.Map (Line.Index P))}
    {K : ℕ → Table.Map (P × ℕ)}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 1536

structure Record (l : Filter ℕ) (w : ℕ → ℝ) (T : Line.Trace X P)
    (K : ℕ → Table.Map (P × ℕ)) (k : ℕ) (γ η : ℝ) where
  ρ : ℝ
  σ : ℝ
  time : ρ ∈ Set.Ioo (0:ℝ) 1
  shell : σ ∈ Set.Ioo (0:ℝ) 1
  extra : γ < ρ*η
  charge : 1/2 < σ*η^k
  table : Family ℕ X (Table.Map (Line.Index P))
  bounded : BoundedCoeff l table
  actual : Line.Reads l w ρ σ table T
  small : (fun s => origin (table s) - Line.lift P time shell (K s)) =O[l] w

omit [Fintype P] [DiscreteMeasurableSpace P] in
theorem records {κ : Type} {F : Flow.Frame κ} {q : Family ℕ X (Table.Map F.Tone)}
    {v : Family ℕ X X} {z : Table.Map F.Tone → Table.Map (P × ℕ)}
    (hw : PositiveScale l w) (hv : (fun s => origin (v s)) =O[l] w)
    (h : Line.Record l w v q z T)
    {a b : ℝ} (r : Weights k a b) (i : ℕ) :
    ∃ R : Record l w T (fun s => z (origin (q s))) k (r.rate i) (r.rate (i+1)),
      ∃ Z : Family ℕ X (Table.Map (Line.Index P)),
        Evaluates l w q (fun x => Line.lift P R.time R.shell (z x)) Z ∧
          Modulo l w v R.table Z := by
  obtain ⟨⟨ρ,hρ,ht⟩,⟨σ,hσ,hk⟩⟩ := r.select i
  obtain ⟨A,Z,ha,hz,hm,hr⟩ := h hρ hσ
  exact ⟨⟨ρ,σ,hρ,hσ,ht,hk,A,ha,hr,difference hw hv hm hz⟩,Z,hz,hm⟩

namespace Record

variable (r : Record l w T K k γ η)

def Exact (b m : ℕ → ℕ) : Prop :=
  Aligned l w b m r.ρ r.σ r.table T

def At (s B n : ℕ) : Prop :=
  ∀ M i, i ≤ n → n ≤ M → ∀ (x : X) (t : ℤ) (j : ℕ),
    |(t:ℝ)| ≤ (B:ℝ) * window w s → j < depth w B s →
      sample P t j (r.table s i (fun _ => x)) =
        Line.fee r.ρ r.σ t j • traceAt T s M x t j i

theorem late (B n : ℕ) : ∀ᶠ s in l, r.At s B n := by
  filter_upwards [align_at r.actual B] with s hs M i hi hn
  exact hs M i (hi.trans hn)

omit [Fintype P] in
theorem exact_of_late {N : ℕ → ℕ} (hn : Tendsto N l atTop) (hm : ∀ᶠ s in l, N s ≤ m s)
    (h : ∀ᶠ s in l, r.At s (b s) (N s)) : r.Exact b m := by
  intro i
  filter_upwards [hn.eventually (eventually_ge_atTop i),hm,h] with s hi hs he
  exact he (m s) i hi hs

end Record

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
