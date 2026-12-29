module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Normalize

/-! The compact window can be restricted to the closure of valid
drawings. Continuity of the reading is only needed within that closure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight

open Set Filter
open scoped Topology

variable {A B C₀ C η : ℝ}

def validClosure (A B : ℝ) (s : Shape) : Set (Data s) := closure {x | Valid A B x}

def legalWindow (A B : ℝ) (s : Shape) (R : ℝ) : Set (Data s) :=
  Compact.window s R ∩ validClosure A B s

theorem isCompact_legalWindow (A B : ℝ) (s : Shape) (R : ℝ) :
    IsCompact (legalWindow A B s R) :=
  (Compact.isCompact_window s R).inter_right isClosed_closure

theorem repr_mem_legalWindow (hB : 0 < B) (ω : Graph A B) {R : ℝ} (hω : cost ω ≤ R) :
    Normalize.repr hB ω ∈ legalWindow A B ω.1 R := by
  refine ⟨?_, subset_closure (Normalize.drawing hB ω.2).property⟩
  rcases Normalize.repr_geometry hB ω with h | ⟨hd, h0⟩
  · let _ : IsEmpty (Node ω.1) := h
    exact Compact.mem_window_of_empty R (Normalize.repr hB ω)
  · exact Compact.mem_window hB (Normalize.repr hB ω) hd h0 ((Normalize.repr_budget hB ω).le.trans hω)

theorem uniform_on_legal_budget {X : Type*} [TopologicalSpace X] {p : X}
    (hB : 0 < B) {R ε : ℝ} (hε : 0 < ε) (F : (s : Shape) → X × Data s → ℝ)
    (hF : ∀ s z, z ∈ legalWindow A B s R →
      ContinuousWithinAt (F s) (univ ×ˢ validClosure A B s) (p, z)) :
    ∀ᶠ q in 𝓝 p, ∀ ω : Graph A B, cost ω ≤ R →
      |F ω.1 (q, Normalize.repr hB ω) - F ω.1 (p, Normalize.repr hB ω)| ≤ ε := by
  have near (s : Shape) : ∀ᶠ q in 𝓝 p, ∀ z ∈ legalWindow A B s R,
      |F s (q, z) - F s (p, z)| ≤ ε := by
    let K := legalWindow A B s R
    let D : Set (X × Data s) := univ ×ˢ K
    let Q : X × Data s → X × Data s := fun v => (p, v.2)
    let W : Set (X × Data s) := {v | |F s v - F s (Q v)| < ε}
    have hK := isCompact_legalWindow A B s R
    have hQ : Continuous Q := continuous_const.prodMk continuous_snd
    have hQQ : MapsTo Q D D := fun v hv => ⟨mem_univ _, hv.2⟩
    have hw : W ∈ 𝓝ˢ[D] (({p} : Set X) ×ˢ K) := by
      refine (isCompact_singleton.prod hK).mem_nhdsSet_inf_of_forall ?_
      rintro ⟨q, z⟩ ⟨hq, hz⟩
      have he : q = p := mem_singleton_iff.mp hq
      subst q
      have hf : ContinuousWithinAt (F s) D (p, z) :=
        (hF s z hz).mono (prod_mono Subset.rfl inter_subset_right)
      have hfixed : ContinuousWithinAt (F s ∘ Q) D (p, z) :=
        (show ContinuousWithinAt (F s) D (Q (p, z)) from hf).comp
          hQ.continuousAt.continuousWithinAt hQQ
      have hd := (hf.sub hfixed).abs
      exact hd.eventually (gt_mem_nhds (by simpa [Q] using hε))
    rw [show D = (univ : Set X) ×ˢ K from rfl,
      isCompact_singleton.nhdsSetWithin_prod_eq hK, nhdsSetWithin_univ, nhdsSet_singleton,
      nhdsSetWithin, inf_eq_right.mpr principal_le_nhdsSet] at hw
    obtain ⟨P, hP, Z, hZ, hPZ⟩ := mem_prod_iff.mp hw
    refine Filter.mem_of_superset hP fun q hq z hz => ?_
    have hqz : (q, z) ∈ W := hPZ ⟨hq, mem_principal.mp hZ hz⟩
    exact le_of_lt (show |F s (q, z) - F s (p, z)| < ε from hqz)
  have hs := ((Compact.finite_budget_shapes B R).eventually_all).mpr fun s _ => near s
  exact hs.mono fun q hq ω hω =>
    hq ω.1 ⟨ω.2.val, hω⟩ (Normalize.repr hB ω) (repr_mem_legalWindow hB ω hω)

theorem continuousAt_on_legal {X : Type*} [TopologicalSpace X] {p : X}
    (hC₀ : 0 < C₀) (hC : C₀ ≤ C) (hB : 1 ≤ B) (hη : 0 < η)
    (F : (s : Shape) → X × Data s → ℝ)
    (hF : ∀ R s z, z ∈ legalWindow A B s R →
      ContinuousWithinAt (F s) (univ ×ˢ validClosure A B s) (p, z))
    (hm : ∀ q, Measurable (fun ω : Graph A B => F ω.1 (q, Normalize.repr (zero_lt_one.trans_le hB) ω)))
    (hb : ∀ q, Bound C₀ (fun ω : Graph A B => F ω.1 (q, Normalize.repr (zero_lt_one.trans_le hB) ω))) :
    ContinuousAt (fun q => table hC₀ hC hB hη.le
      (fun ω => F ω.1 (q, Normalize.repr (zero_lt_one.trans_le hB) ω)) (hm q) (hb q)) p := by
  let U (q : X) (ω : Graph A B) := F ω.1 (q, Normalize.repr (zero_lt_one.trans_le hB) ω)
  exact tendsto hC₀ hC hB hη U (U p) hm (hm p) hb (hb p)
    (fun R ε hε => uniform_on_legal_budget (zero_lt_one.trans_le hB) hε F (hF R))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight
end
