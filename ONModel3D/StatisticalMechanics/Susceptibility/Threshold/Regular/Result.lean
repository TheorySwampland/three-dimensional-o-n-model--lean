module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Extract
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Result

/-! Simultaneous compactness on the original rounded kernels.
The directional differences are used only through the derivative of
the limiting kernel in its first magnetic position. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular

open Filter Direction Determinant

theorem extract {β : ℝ} {F : ℕ → Frame} {R : ℕ → ℕ} (hr : Tendsto R atTop atTop)
    (hs : Step β F R) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ m l : Pair, ∃ f h : Triple,
      Limits β (F ∘ u) m l f h ∧
      (∀ x z, x ≠ z → DifferentiableAt ℝ (fun y => m y z) x) ∧
      ∀ x z, x ≠ z → DifferentiableAt ℝ (fun y => l y z) x := by
  obtain ⟨M,L,G,H,he,hb⟩ := hs
  obtain ⟨a,ha,m,hm,hdm⟩ := pair_extract (A := fun i => (F i).m β) (M := M) hr
    (fun _ _ h => (hb.pair hr h).1) (he.mono fun _ h => h.1) tendsto_id
  obtain ⟨b,hb',l,hl,hdl⟩ := pair_extract (A := fun i => (F i).l β) (M := L) hr
    (fun _ _ h => (hb.pair hr h).2) (he.mono fun _ h => h.2.1) ha.tendsto_atTop
  obtain ⟨c,hc,f,hf⟩ := triple_extract (A := fun i => (F i).f β) (G := G) hr
    (fun _ _ _ h₁ h₂ h₃ => (hb.triple hr h₁ h₂ h₃).1) (he.mono fun _ h => h.2.2.1)
    (ha.comp hb').tendsto_atTop
  obtain ⟨d,hd,h,hh⟩ := triple_extract (A := fun i => (F i).h β) (G := H) hr
    (fun _ _ _ h₁ h₂ h₃ => (hb.triple hr h₁ h₂ h₃).2) (he.mono fun _ h => h.2.2.2)
    ((ha.comp hb').comp hc).tendsto_atTop
  exact ⟨a ∘ b ∘ c ∘ d,ha.comp (hb'.comp (hc.comp hd)),m,l,f,h,
    ⟨reindex_pair hm (hb'.comp (hc.comp hd)).tendsto_atTop,
      reindex_pair hl (hc.comp hd).tendsto_atTop, reindex_triple hf hd.tendsto_atTop,hh⟩,
    hdm,hdl⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular
