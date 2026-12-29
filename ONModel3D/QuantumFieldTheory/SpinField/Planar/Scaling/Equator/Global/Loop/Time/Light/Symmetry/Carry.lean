module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Pair

/-! # Fixed local representatives of the transported vacuum vectors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Filter
open Edge (weak)
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ω : H} {V : Ultrafilter ι} {ξ : ι → H} {u : ι → Motion H}
    {A B C D : H →L[ℂ] H}

/-- A pair of fixed local operators whose vacuum vectors are transported
one to the other along the selected records. -/
def Carries (V : Ultrafilter ι) (ξ : ι → H) (u : ι → Motion H)
    (A B : H →L[ℂ] H) : Prop :=
  Tracks V ξ u A (fun _ => B)

theorem carries_iff :
    Carries V ξ u A B ↔ Tendsto (fun i => u i (A (ξ i)) - B (ξ i)) V (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.symm

theorem Carries.inv (h : Carries V ξ u A B) : Carries V ξ u⁻¹ B A := by
  unfold Carries Tracks at h ⊢
  refine h.congr fun i => ?_
  change _ = ‖(u i).symm (B (ξ i)) - A (ξ i)‖
  rw [← (u i).norm_map ((u i).symm _ - _),map_sub,(u i).apply_symm_apply,norm_sub_rev]

theorem Carries.add (h : Carries V ξ u A B) (k : Carries V ξ u C D) :
    Carries V ξ u (A+C) (B+D) := by
  rw [carries_iff] at h k ⊢
  simpa only [add_apply,map_add,sub_add_sub_comm,add_zero] using h.add k

theorem Carries.smul (h : Carries V ξ u A B) (z : ℂ) :
    Carries V ξ u (z • A) (z • B) := by
  rw [carries_iff] at h ⊢
  simpa only [smul_apply,map_smul,smul_sub,smul_zero] using h.const_smul z

variable [CompleteSpace H] {M : Set ℂ → VonNeumannAlgebra H}

theorem Carries.norm (k : Carries V ξ u A B) (h : Ambient Ω M)
    (c : Condition Ω M V ξ) (ha : Local M A) (hb : Local M B) :
    ‖B Ω‖ = ‖A Ω‖ := by
  have ht := norm_of_self_inner (Tracks.inner k k c h ha ha hb.rows hb.rows)
  exact tendsto_nhds_unique (tendsto_const_nhds (x := ‖B Ω‖)) ht

theorem Condition.replace (c : Condition Ω M V ξ) (h : Ambient Ω M)
    {X : ι → H →L[ℂ] H} (hX : Rows M X) (hb : Local M B)
    (hx : Tracks V ξ u A X) (ht : Tendsto (fun i => X i Ω) V (𝓝 (B Ω))) :
    Carries V ξ u A B := by
  let Y := fun i => X i - B
  have hY : Rows M Y := hX.sub hb.rows h
  have h₀ : Tendsto (fun i => Y i Ω) V (𝓝 (0 : H)) := by
    simpa only [Y,sub_apply,sub_self] using ht.sub_const (B Ω)
  have h₁ : Tendsto (fun i => ⟪Y i (ξ i),Y i (ξ i)⟫_ℂ) V (𝓝 ⟪(0:H),0⟫_ℂ) := by
    simpa only [sub_add_cancel,zero_add] using (c.pair h hY hY).add (h₀.inner h₀)
  have h₂ := norm_of_self_inner h₁
  unfold Carries Tracks
  unfold Tracks at hx
  have hs := hx.add h₂
  rw [norm_zero,add_zero] at hs
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun i => norm_sub_le_norm_sub_add_norm_sub _ (X i (ξ i)) _) hs

theorem Models.carry (k : Models V ξ u M) (h : Ambient Ω M) (c : Condition Ω M V ξ)
    (s : Test M) : ∃ B ∈ M s.window, Carries V ξ u s.op B := by
  obtain ⟨X,ha,⟨K,hb⟩,hx⟩ := k s
  have hB : weak V X hb ∈ M s.window := weak_mem hb (.of_forall ha)
  exact ⟨_,hB,c.replace h ⟨_,s.isOpen,s.bounded,ha,K,hb⟩
    ⟨_,s.isOpen,s.bounded,hB⟩ hx (k.strong c h s ha hb hx)⟩

theorem Models.lift (k : Models V ξ u M) (h : Ambient Ω M) (c : Condition Ω M V ξ)
    (ha : Local M A) : ∃ B, Local M B ∧ Carries V ξ u A B := by
  obtain ⟨s,rfl⟩ := ha.test h.generated
  obtain ⟨B,hB,hAB⟩ := k.carry h c s
  exact ⟨B,⟨_,s.isOpen,s.bounded,hB⟩,hAB⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
