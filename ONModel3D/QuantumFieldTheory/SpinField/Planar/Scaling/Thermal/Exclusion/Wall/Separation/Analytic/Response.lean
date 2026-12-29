module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Path

/-! A first response is certified by a lattice table together with
its coordinate increments. The table may use different local source
representatives provided their scalar replacement errors vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℝ} {g : ℝ → ι → ℝ} {t D : ℝ}
    {G : ℝ → ℝ}

def Response (l : Filter ι) (N : ι → ℝ) (g : ℝ → ι → ℝ) (t D : ℝ) : Prop :=
  ∃ (n : ℕ) (X : ι → (Fin n → ℤ) → ℝ) (p : ℝ → ι → Fin n → ℤ) (a v w : Fin n → ℝ),
    (∀ᶠ u in 𝓝 t, ∀ i, Tendsto (fun j => (p u j i:ℝ)/N j) l (𝓝 (a i + (u-t)*v i))) ∧
    (∀ᶠ u in 𝓝 t, Tendsto (fun j => X j (p u j) - g u j) l (𝓝 0)) ∧
    Edges l N X p t w ∧ ∑ i, v i * w i = D

theorem Response.derivative [l.NeBot] (h : Response l N g t D) (hn : Tendsto N l atTop)
    (hg : ∀ᶠ u in 𝓝 t, Tendsto (g u) l (𝓝 (G u))) :
    HasDerivAt G D t := by
  obtain ⟨n,X,p,a,v,w,hp,he,hw,rfl⟩ := h
  refine Walk.derivative (hn.eventually (eventually_gt_atTop 0)) hp ?_ hw
  filter_upwards [he,hg] with u hu hv
  simpa only [sub_add_cancel,zero_add] using hu.add hv

theorem rounded_response {n : ℕ} (hn : Tendsto N l atTop) (X : ι → (Fin n → ℤ) → ℝ)
    (a v w : Fin n → ℝ) (t : ℝ)
    (he : ∀ᶠ u in 𝓝 t, Tendsto (fun j => X j (fun i => ⌊(a i + (u-t)*v i)*N j⌋) - g u j)
      l (𝓝 0))
    (hw : Edges l N X (fun u j i => ⌊(a i + (u-t)*v i)*N j⌋) t w) :
    Response l N g t (∑ i, v i * w i) :=
  ⟨n,X,_,a,v,w,.of_forall fun _ _ => rounded hn _,he,hw,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
end
