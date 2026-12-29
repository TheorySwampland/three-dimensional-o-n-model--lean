module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight.Limit

/-! Joint continuity on one compact window per shape gives uniform
convergence over each bounded-budget class. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight

open Filter Set
open scoped Topology

variable {A B C₀ C η : ℝ}

theorem uniform_on_budget_of_joint {X : Type*} [TopologicalSpace X] {p : X}
    {R ε : ℝ} (hε : 0 < ε) (repr : (ω : Graph A B) → Data ω.1)
    (hr : ∀ ω, cost ω ≤ R → repr ω ∈ Compact.window ω.1 R)
    (F : (s : Shape) → X × Data s → ℝ)
    (hF : ∀ s z, z ∈ Compact.window s R → ContinuousAt (F s) (p, z)) :
    ∀ᶠ q in 𝓝 p, ∀ ω, cost ω ≤ R →
      |F ω.1 (q, repr ω) - F ω.1 (p, repr ω)| ≤ ε := by
  have near (s : Shape) : ∀ᶠ q in 𝓝 p, ∀ z ∈ Compact.window s R,
      |F s (q, z) - F s (p, z)| ≤ ε := by
    let W : Set (X × Data s) := {v | |F s v - F s (p, v.2)| < ε}
    have hw : W ∈ 𝓝 p ×ˢ 𝓝ˢ (Compact.window s R) := by
      refine (Compact.isCompact_window s R).mem_prod_nhdsSet_of_forall fun z hz => ?_
      rw [← nhds_prod_eq]
      have hp : ContinuousAt (fun _ : X × Data s => p) (p, z) := continuous_const.continuousAt
      have hz' : ContinuousAt (Prod.snd : X × Data s → Data s) (p, z) :=
        continuous_snd.continuousAt
      have hfixed : ContinuousAt (fun v : X × Data s => F s (p, v.2)) (p, z) :=
        (hF s z hz).comp₂ hp hz'
      have hd := ((hF s z hz).sub hfixed).abs
      exact hd.eventually (gt_mem_nhds (by simpa using hε))
    obtain ⟨P, hP, Z, hZ, hPZ⟩ := mem_prod_iff.mp hw
    refine Filter.mem_of_superset hP fun q hq z hz => ?_
    have hqz : (q, z) ∈ W := hPZ ⟨hq, subset_of_mem_nhdsSet hZ hz⟩
    exact le_of_lt (show |F s (q, z) - F s (p, z)| < ε from hqz)
  have hs := ((Compact.finite_budget_shapes B R).eventually_all).mpr fun s _ => near s
  exact hs.mono fun q hq ω hω => hq ω.1 ⟨ω.2.val, hω⟩ (repr ω) (hr ω hω)

theorem continuousAt_of_joint {X : Type*} [TopologicalSpace X] {p : X}
    (hC₀ : 0 < C₀) (hC : C₀ ≤ C) (hB : 1 ≤ B) (hη : 0 < η)
    (repr : (ω : Graph A B) → Data ω.1)
    (hroot : ∀ ω, IsEmpty (Node ω.1) ∨
      (diameter B (repr ω) = 1 ∧ ∃ i, center (repr ω) i = 0))
    (hbudget : ∀ ω, budget B (repr ω) ≤ cost ω)
    (F : (s : Shape) → X × Data s → ℝ)
    (hF : ∀ R s z, z ∈ Compact.window s R → ContinuousAt (F s) (p, z))
    (hm : ∀ q, Measurable (fun ω => F ω.1 (q, repr ω)))
    (hb : ∀ q, Bound C₀ (fun ω => F ω.1 (q, repr ω))) :
    ContinuousAt (fun q => table hC₀ hC hB hη.le
      (fun ω => F ω.1 (q, repr ω)) (hm q) (hb q)) p := by
  refine tendsto hC₀ hC hB hη (fun q ω => F ω.1 (q, repr ω))
    (fun ω => F ω.1 (p, repr ω)) hm (hm p) hb (hb p) fun R ε hε => ?_
  refine uniform_on_budget_of_joint hε repr (fun ω hω => ?_) F (hF R)
  rcases hroot ω with h | ⟨hd, h0⟩
  · let _ : IsEmpty (Node ω.1) := h
    exact Compact.mem_window_of_empty R (repr ω)
  · exact Compact.mem_window (zero_lt_one.trans_le hB) (repr ω) hd h0 ((hbudget ω).trans hω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight
