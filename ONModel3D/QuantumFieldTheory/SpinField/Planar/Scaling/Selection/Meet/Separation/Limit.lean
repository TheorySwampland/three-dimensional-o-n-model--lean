module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Atom

/-! The raw outer word can be passed to a limiting pair law by
convergence of only the initial word probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation

open MeasureTheory Filter
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Sensor Word)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

variable {A H : Type} {r k m n N : ℕ}

theorem near_root (hm : m ≤ n) (hk : k ≤ combine m r) :
    near (H := H) (A := A) hm (root hk) = word k Prod.fst := by
  funext p
  exact root_group hm hk (window (box (combine n r)) p.1)

variable [Fintype A] [Fintype H] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (K : Site → Word H r → Law A) (q : Measure (Site → H)) [IsProbabilityMeasure q]
    (ν : ProbabilityMeasure Ω) {c : ℕ → Site} {L : ℕ → ℕ} (Q : ∀ i, Sensor H (c i) (L i))

theorem limit (hm : m ≤ n) (hn : n ≤ N) (hk : k ≤ combine m r)
    (ht : ∀ w : Word H (combine N r), Tendsto (fun i => (Q i).mass ν w)
      atTop (𝓝 (q.real {x | window (box (combine N r)) x = w})))
    (p : Word A n × Word H k × Word A n × Outside (Word H r) n N) :
    Tendsto (fun i => (sample (one (Q i) r K) (root hk) N n ν).real {p})
      atTop (𝓝 ((observed (pair K q) (word k Prod.fst)
        (remote r n N) (word n Prod.snd)).real {p})) := by
  obtain ⟨y,u,y',v⟩ := p
  rw [← near_root hm hk,observed_atom hm _ K q hn]
  simp_rw [atom _ _ ν hm hn]
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun h _ => ?_)
  have he (i : ℕ) :
      (one (Q i) r K).history.mass ν (glue n N h v) =
        (Q i).mass ν ((group H N r).symm (glue n N h v)) := by
    apply integral_congr_ae
    refine .of_forall fun σ => ?_
    simpa only [one,Equiv.apply_symm_apply] using
      grouped_mass (Q i) σ ((group H N r).symm (glue n N h v))
  simp_rw [he]
  exact ((ht _).mul_const _).mul_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation
