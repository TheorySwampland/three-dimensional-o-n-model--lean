module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Limit.Shell


/-! A convergent sequence of finite-depth packed graphs tests a single retained exterior functional. No uniform estimate for its far shells is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit

open Filter
open scoped Topology
open Radial

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def packed (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  LinearMap.range (ContinuousLinearMap.apply ℝ ℝ : H →L[ℝ] (H →L[ℝ] ℝ) →L[ℝ] ℝ).toLinearMap

def shells (L : H →L[ℝ] ℝ) (S : ℕ → H →L[ℝ] H) (k : ℕ) :=
  ∑ i ∈ Finset.range k, L.comp (S i)

theorem represent_shells {L V : H →L[ℝ] ℝ} {S : ℕ → H →L[ℝ] H}
    (h : ∀ v b, Tendsto (fun k =>
      ∑ i ∈ Finset.range k, L (S i v)) atTop (𝓝 b) → V v = b) :
    represents (packed H) (shells L S) V := by
  rintro _ ⟨x,rfl⟩ b hb
  refine h x b (hb.congr fun k => ?_)
  change shells L S k x = _
  rw [shells,_root_.sum_apply]
  rfl

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {C : Cell E I} {x : ℕ → E} {a c : ℝ} {A T : ℕ → E →L[ℝ] E} {B : ℕ → E}
    {L W : H →L[ℝ] ℝ} {S : ℕ → H →L[ℝ] H}

theorem outward (h : Approach C A T B) (d : E)
    (hh : ∀ j, orbit C A T B d j - C.project (orbit C A T B d j) - C.background ∈ C.kernel)
    (P : ℕ → I → E →L[ℝ] ℝ) (V : ℕ → I → ℝ) (s : ℕ → Finset I)
    (q : ℕ → ℝ) (U : ℕ → H) (u : H)
    (hr : ∀ i, Tendsto (fun j => P j i) atTop (𝓝 (C.probe i)))
    (hv : ∀ i, Tendsto (fun j => V j i) atTop (𝓝 (C.gap i)))
    (hs : Tendsto s atTop atTop) (hq : Tendsto q atTop (𝓝 c))
    (hu : Tendsto U atTop (𝓝 u))
    (he : ∀ j, HasSum (fun i => P j i (orbit C A T B d j) + V j i) (q j))
    (hz : ∀ v b, Tendsto (fun k =>
      ∑ i ∈ Finset.range k, L (S i v)) atTop (𝓝 b) → W v = b)
    (hk : ∀ n j, L (S n (U j)) = (∑ i ∈ s (n+1), V j i) - ∑ i ∈ s n, V j i)
    (hf : Fine C x a) (hd : ∀ i ∉ s 0, C.probe i = 0)
    (hj : ∀ j i, i ∉ s 0 → P j i = 0) (hm : ∀ n, s 0 ⊆ s n) :
    Response C (response C) c := by
  let e : H →L[ℝ] (H →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  refine shell_response h d hh P V s q (e ∘ U) hr hv hs hq
    ((e.continuous.tendsto u).comp hu) he (represent_shells hz)
    (fun j => ⟨U j,rfl⟩) ⟨u,rfl⟩ ?_ hf hd hj hm
  intro n j
  change shells L S n (U j) = _
  rw [shells,_root_.sum_apply]
  simp only [ContinuousLinearMap.comp_apply,hk]
  exact Finset.sum_range_sub (fun k => ∑ i ∈ s k, V j i) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit
end
