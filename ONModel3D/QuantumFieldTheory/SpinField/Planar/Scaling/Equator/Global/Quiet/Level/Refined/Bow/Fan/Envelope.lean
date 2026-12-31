module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Motion

/-! Touching disks for a compact family of open caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric Real

variable {s t : ℝ} {f : ℂ → ℝ → ℝ} {x : ℂ}

def someCap (f : ℂ → ℝ → ℝ) (s t : ℝ) := {x : ℂ | ∃ u ∈ Icc s t, 0 < f x u}
def eachCap (f : ℂ → ℝ → ℝ) (s t : ℝ) := {x : ℂ | ∀ u ∈ Icc s t, 0 < f x u}

theorem closed_some (hf : Continuous (fun p : ℂ × ℝ => f p.1 p.2)) (s t : ℝ) :
    IsClosed {x : ℂ | ∃ u ∈ Icc s t, 0 ≤ f x u} := by
  let A := {p : ℂ × Icc s t | 0 ≤ f p.1 p.2}
  have ha : IsClosed A :=
    isClosed_le continuous_const
      (hf.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  convert isClosedMap_fst_of_compactSpace A ha using 1
  ext x
  constructor
  · rintro ⟨u,hu,hx⟩
    exact ⟨(x,⟨u,hu⟩),hx,rfl⟩
  rintro ⟨⟨y,u⟩,hy,rfl⟩
  exact ⟨u.val,u.property,hy⟩

theorem open_some (hf : Continuous (fun p : ℂ × ℝ => f p.1 p.2)) (s t : ℝ) :
    IsOpen (someCap f s t) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro y ⟨u,hu,hx⟩
  exact ⟨{x : ℂ | 0 < f x u},fun _ hy => ⟨u,hu,hy⟩,
    isOpen_lt continuous_const (hf.comp (continuous_id.prodMk continuous_const)),hx⟩

theorem open_each (hf : Continuous (fun p : ℂ × ℝ => f p.1 p.2)) (s t : ℝ) :
    IsOpen (eachCap f s t) := by
  have hc := closed_some (f := fun y u => -f y u) hf.neg s t
  convert hc.isOpen_compl using 1
  ext x
  simp [eachCap]

theorem closure_some (hf : Continuous (fun p : ℂ × ℝ => f p.1 p.2))
    (hx : x ∈ closure (someCap f s t)) :
    ∃ u ∈ Icc s t, 0 ≤ f x u := by
  refine closure_minimal ?_ (closed_some hf s t) hx
  rintro y ⟨u,hu,hy⟩
  exact ⟨u,hu,hy.le⟩

theorem closure_each (hf : Continuous (fun p : ℂ × ℝ => f p.1 p.2))
    (hx : x ∈ closure (eachCap f s t)) :
    ∀ u ∈ Icc s t, 0 ≤ f x u := by
  intro u hu
  have hc : IsClosed {y : ℂ | 0 ≤ f y u} :=
    isClosed_le continuous_const (hf.comp (continuous_id.prodMk continuous_const))
  exact closure_minimal (fun _ hy => (hy u hu).le) hc hx

theorem frontier_some (hf : Continuous (fun p : ℂ × ℝ => f p.1 p.2))
    (hx : x ∈ frontier (someCap f s t)) :
    ∃ u ∈ Icc s t, f x u = 0 ∧ (∀ v ∈ Icc s t, f x v ≤ f x u) := by
  obtain ⟨u,hu,hp⟩ := closure_some hf hx.1
  have hl (v : ℝ) (hv : v ∈ Icc s t) : f x v ≤ 0 :=
    le_of_not_gt fun hn => hx.2 (by rw [(open_some hf s t).interior_eq]; exact ⟨v,hv,hn⟩)
  exact ⟨u,hu,le_antisymm (hl u hu) hp,fun v hv => (hl v hv).trans hp⟩

theorem frontier_each (hf : Continuous (fun p : ℂ × ℝ => f p.1 p.2))
    (hx : x ∈ frontier (eachCap f s t)) :
    ∃ u ∈ Icc s t, f x u = 0 ∧ (∀ v ∈ Icc s t, f x u ≤ f x v) := by
  have hp := closure_each hf hx.1
  have hn := hx.2
  rw [(open_each hf s t).interior_eq] at hn
  change ¬∀ u ∈ Icc s t, 0 < f x u at hn
  push Not at hn
  obtain ⟨u,hu,hv⟩ := hn
  exact ⟨u,hu,le_antisymm hv (hp u hu),fun v h => hv.trans (hp v h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
