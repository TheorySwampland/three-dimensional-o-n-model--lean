module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Multiplier

/-! Local tests for the two contributions of each posterior variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare

open Filter Meet Meet.Posterior Meet.Trajectory
open scoped Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {b : Base ι E F}

/-- Local coefficients tested in fixed directions. For higher derivatives
the posterior acts once on the next law and once on a fixed signed input. -/
structure Variations (l : Filter ι) (b : Base ι E F) : Prop where
  potential : ∀ i k v, ∃ x, Tendsto (fun s => b.forward s i (k+2) v) l (𝓝 x)
  law : ∀ i k v, ∃ y, Tendsto
    (fun s => b.posterior s i (k+2) v (b.law s (i+1))) l (𝓝 y)
  signed : ∀ i k v d, ∃ y, Tendsto (fun s => b.posterior s i (k+1) v d) l (𝓝 y)

theorem Variations.nonlinear (h : Variations l b) (i : ℤ) (k : ℕ)
    (v : Fin k → Layers E F) :
    ∃ x, Tendsto (fun s => b.nonlinear s i k v) l (𝓝 x) := by
  match k with
  | 0 => exact ⟨0,tendsto_const_nhds⟩
  | 1 => exact ⟨0,tendsto_const_nhds⟩
  | k+2 =>
    let e : Fin (k+1) ⊕ Fin 1 ≃ Fin (k+2) := finSumFinEquiv.trans (finCongr rfl)
    obtain ⟨x,hx⟩ := h.potential i k (Posterior.potential E F ∘ v)
    obtain ⟨y,hy⟩ := h.law i k (Posterior.potential E F ∘ v)
    obtain ⟨z,hz⟩ := h.signed i k (fun j => (v (e (.inl j))).1.1) (v (e (.inr 0))).2.2
    exact ⟨(x,y+z),hx.prodMk_nhds (hy.add hz)⟩

/-- When the actual base law converges strongly, its response follows
from the same signed tests by the existing pointwise bounds. -/
theorem variations (hQ : ∀ i, ∃ x, Tendsto (fun s => b.law s i) l (𝓝 x))
    (hT : ∀ i k v, ∃ x, Tendsto (fun s => b.forward s i (k+2) v) l (𝓝 x))
    (hU : Growth l b.posterior)
    (hP : ∀ i k v d, ∃ y, Tendsto (fun s => b.posterior s i (k+1) v d) l (𝓝 y)) :
    Variations l b := by
  refine ⟨hT,?_,hP⟩
  intro i k v
  obtain ⟨x,hx⟩ := hQ (i+1)
  obtain ⟨y,hy⟩ := hP i (k+1) v x
  have hb : (fun s => b.posterior s i (k+2) v) =O[l] fun _ => (1:ℝ) := by
    obtain ⟨C,hC⟩ := (hU.fixed i (k+2)).bound
    apply Asymptotics.IsBigO.of_bound (C * ∏ j, ‖v j‖)
    filter_upwards [hC] with s hs
    rw [norm_one,mul_one] at hs ⊢
    exact ((b.posterior s i (k+2)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hs (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hv := Meet.apply_bound hb
    (Asymptotics.isBigO_refl (fun s => b.law s (i+1)-x) l).norm_right
  have he := (hv.trans_tendsto (by simpa using (hx.sub_const x).norm)).add hy
  exact ⟨y,by simpa only [map_sub,sub_add_cancel,zero_add] using he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare
end
