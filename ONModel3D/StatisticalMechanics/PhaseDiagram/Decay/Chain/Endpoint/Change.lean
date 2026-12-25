module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Upper

/-! The scale of the residues can be fixed once for all points at larger distance, and
points with different coordinates have room around them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {m p q q' : Space} {ε ε' : ℝ} {L : ℕ}

/-- All coordinates of the two points are different. -/
def Split (p q : Space) : Prop := ∀ a : Fin 3, p a ≠ q a

theorem Split.symm (h : Split p q) : Split q p := fun a => (h a).symm

theorem Split.far (h : Split p q) : ∀ᶠ r : ℝ in 𝓝[>] 0, Far r p q := by
  refine eventually_all.mpr fun a => ?_
  have h1 : 0 < |p a - q a| := abs_pos.mpr (sub_ne_zero.mpr (h a))
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < |p a - q a| / 4)] with r hr
  linarith [hr.2]

theorem room (h : ‖p‖ < L) : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖p‖ + r < L := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h)] with r hr
  linarith [hr.2]

theorem small_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin

theorem disjoint_ball {s : ℝ} (h : 2 * s < ‖p - q‖) :
    Disjoint (closedBall p s) (closedBall q s) := by
  refine closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm]
  linarith

/-- The two-point function of the residues does not see their scale. -/
theorem link_change (hn : Null i j ν) (hε' : 0 < ε') (hε : ε' ≤ ε) (hpq : 3 * ε < ‖p - q‖)
    (Lp : ‖p‖ + 3 * ε < L) (Lq : ‖q‖ + 3 * ε < L) :
    Tendsto (fun R => link i j ν L ε' R p q - link i j ν L ε R p q) atTop (𝓝 0) := by
  have hr : Room L (3 / 2 * ε) ![p,q] (List.finRange 2) [] := by
    refine ⟨⟨by simp,.nil⟩,fun k _ => ?_,?_,by simp⟩
    · fin_cases k
      · change ‖p‖ + _ < _; linarith
      · change ‖q‖ + _ < _; linarith
    · refine (List.nodup_finRange 2).imp fun {k l} hkl => ?_
      fin_cases k <;> fin_cases l <;> first
        | exact absurd rfl hkl
        | exact disjoint_ball (by change _ < ‖p - q‖; linarith)
        | exact (disjoint_ball (by change _ < ‖p - q‖; linarith)).symm
  refine (hr.change hn (e := fun _ => ε') (e' := fun _ => ε)
    (κ := ![.residue false true,.residue true false]) (fun _ _ => ⟨hε',by linarith⟩)
    (fun _ _ => ⟨by linarith,le_rfl⟩)).congr fun R => ?_
  simp [content,List.finRange_succ,Kind.pieces,link,taken]

theorem fork_change (hn : Null i j ν) (hε' : 0 < ε') (hε : ε' ≤ ε) (h1 : 3 * ε < ‖m - p‖)
    (h2 : 3 * ε < ‖m - q‖) (h3 : 3 * ε < ‖p - q‖) (Lm : ‖m‖ + 3 * ε < L)
    (Lp : ‖p‖ + 3 * ε < L) (Lq : ‖q‖ + 3 * ε < L) :
    Tendsto (fun R => fork i j ν L ε' R m p q - fork i j ν L ε R m p q) atTop (𝓝 0) := by
  have hr : Room L (3 / 2 * ε) ![m,p,q] (List.finRange 3) [] := by
    refine ⟨⟨by simp,.nil⟩,fun k _ => ?_,?_,by simp⟩
    · fin_cases k
      · change ‖m‖ + _ < _; linarith
      · change ‖p‖ + _ < _; linarith
      · change ‖q‖ + _ < _; linarith
    · refine (List.nodup_finRange 3).imp fun {k l} hkl => ?_
      have d1 : Disjoint (closedBall m (3 / 2 * ε)) (closedBall p (3 / 2 * ε)) :=
        disjoint_ball (by linarith)
      have d2 : Disjoint (closedBall m (3 / 2 * ε)) (closedBall q (3 / 2 * ε)) :=
        disjoint_ball (by linarith)
      have d3 : Disjoint (closedBall p (3 / 2 * ε)) (closedBall q (3 / 2 * ε)) :=
        disjoint_ball (by linarith)
      fin_cases k <;> fin_cases l <;> first
        | exact absurd rfl hkl
        | exact d1
        | exact d2
        | exact d3
        | exact d1.symm
        | exact d2.symm
        | exact d3.symm
  refine (hr.change hn (e := fun _ => ε') (e' := fun _ => ε)
    (κ := ![.double true,.residue true false,.residue true false]) (fun _ _ => ⟨hε',by linarith⟩)
    (fun _ _ => ⟨by linarith,le_rfl⟩)).congr fun R => ?_
  simp [content,List.finRange_succ,Kind.pieces,fork,taken]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
