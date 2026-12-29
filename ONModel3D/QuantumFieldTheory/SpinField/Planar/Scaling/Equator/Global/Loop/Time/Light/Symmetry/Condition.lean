module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Weak

/-! # Conditional vectors and transported vacuum coefficients -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Set Filter
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {V : Ultrafilter ι} {ξ : ι → H} {u : ι → Motion H}

/-- Uniformly bounded operators in one bounded window. -/
def Rows (M : Set ℂ → VonNeumannAlgebra H) (X : ι → H →L[ℂ] H) : Prop :=
  ∃ C : Set ℂ, IsOpen C ∧ Bornology.IsBounded C ∧
    (∀ i, X i ∈ M C) ∧ ∃ K : ℝ, ∀ i, ‖X i‖ ≤ K

/-- Local states after selecting a remote record. -/
structure Condition (Ω : H) (M : Set ℂ → VonNeumannAlgebra H)
    (V : Ultrafilter ι) (ξ : ι → H) : Prop where
  unit : ∀ i, ‖ξ i‖ = 1
  limit : ∀ X, Rows M X →
    Tendsto (fun i => ⟪ξ i,X i (ξ i)⟫_ℂ - ⟪Ω,X i Ω⟫_ℂ) V (𝓝 0)

/-- The test on the selected vector can be implemented by a local operator. -/
def Tracks (V : Ultrafilter ι) (ξ : ι → H) (u : ι → Motion H)
    (A : H →L[ℂ] H) (X : ι → H →L[ℂ] H) : Prop :=
  Tendsto (fun i => ‖u i (A (ξ i)) - X i (ξ i)‖) V (𝓝 0)

variable {A B : H →L[ℂ] H} {X Y : ι → H →L[ℂ] H}

theorem Local.rows (ha : Local M A) : Rows M (fun _ : ι => A) := by
  obtain ⟨C,ho,hb,h⟩ := ha
  exact ⟨C,ho,hb,fun _ => h,‖A‖,fun _ => le_rfl⟩

theorem Rows.sub (hx : Rows M X) (hy : Rows M Y) (h : Ambient Ω M) :
    Rows M (fun i => X i - Y i) := by
  obtain ⟨C,ho,hb,ha,K,hK⟩ := hx
  obtain ⟨D,hd,hD,hb',L,hL⟩ := hy
  refine ⟨C ∪ D,ho.union hd,hb.union hD,fun i => ?_,K+L,fun i => ?_⟩
  · exact sub_mem (h.generated.mono subset_union_left (ha i))
      (h.generated.mono subset_union_right (hb' i))
  · exact (norm_sub_le _ _).trans (add_le_add (hK i) (hL i))

theorem Condition.pair (c : Condition Ω M V ξ) (h : Ambient Ω M)
    (hx : Rows M X) (hy : Rows M Y) :
    Tendsto (fun i => ⟪X i (ξ i),Y i (ξ i)⟫_ℂ - ⟪X i Ω,Y i Ω⟫_ℂ) V (𝓝 0) := by
  obtain ⟨C,ho,hb,ha,K,hK⟩ := hx
  obtain ⟨D,hd,hD,hb',L,hL⟩ := hy
  have hs : Rows M (fun i => star (X i) * Y i) := by
    refine ⟨C ∪ D,ho.union hd,hb.union hD,fun i => ?_,K*L,fun i => ?_⟩
    · exact mul_mem (star_mem (h.generated.mono subset_union_left (ha i)))
        (h.generated.mono subset_union_right (hb' i))
    · refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hL i) (norm_nonneg _)
        ((norm_nonneg _).trans (hK i)))
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact (ContinuousLinearMap.adjoint.norm_map _).trans_le (hK i)
  simpa only [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right] using c.limit _ hs

theorem Condition.local_inner (c : Condition Ω M V ξ) (h : Ambient Ω M)
    (ha : Local M A) (hb : Local M B) :
    Tendsto (fun i => ⟪A (ξ i),B (ξ i)⟫_ℂ) V (𝓝 ⟪A Ω,B Ω⟫_ℂ) := by
  simpa only [sub_add_cancel,zero_add] using
    (c.pair h ha.rows hb.rows).add_const ⟪A Ω,B Ω⟫_ℂ

omit [CompleteSpace H] in
theorem norm_of_self_inner {x : ι → H} {y : H}
    (hh : Tendsto (fun i => ⟪x i,x i⟫_ℂ) V (𝓝 ⟪y,y⟫_ℂ)) :
    Tendsto (fun i => ‖x i‖) V (𝓝 ‖y‖) := by
  have h := (Complex.continuous_re.tendsto _).comp hh
  simpa only [Function.comp_def,← RCLike.re_eq_complex_re,← norm_eq_sqrt_re_inner] using h.sqrt

theorem Condition.local_norm (c : Condition Ω M V ξ) (h : Ambient Ω M) (ha : Local M A) :
    Tendsto (fun i => ‖A (ξ i)‖) V (𝓝 ‖A Ω‖) :=
  norm_of_self_inner (c.local_inner h ha ha)

theorem Tracks.inner (hx : Tracks V ξ u A X) (hy : Tracks V ξ u B Y)
    (c : Condition Ω M V ξ) (h : Ambient Ω M) (ha : Local M A) (hb : Local M B)
    (hX : Rows M X) (hY : Rows M Y) :
    Tendsto (fun i => ⟪X i Ω,Y i Ω⟫_ℂ) V (𝓝 ⟪A Ω,B Ω⟫_ℂ) := by
  have hh₀ := c.pair h hX hY
  obtain ⟨_,_,_,_,K,hK⟩ := hX
  have h₁ : Tendsto (fun i => ⟪u i (A (ξ i)), u i (B (ξ i))⟫_ℂ -
      ⟪X i (ξ i),Y i (ξ i)⟫_ℂ) V (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    unfold Tracks at hx hy
    have hh := (hx.mul_const ‖B‖).add (hy.const_mul K)
    rw [zero_mul,mul_zero,add_zero] at hh
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hh
    have e : ⟪u i (A (ξ i)),u i (B (ξ i))⟫_ℂ - ⟪X i (ξ i),Y i (ξ i)⟫_ℂ =
        ⟪u i (A (ξ i)) - X i (ξ i),u i (B (ξ i))⟫_ℂ +
        ⟪X i (ξ i),u i (B (ξ i)) - Y i (ξ i)⟫_ℂ := by
      rw [inner_sub_left,inner_sub_right,sub_add_sub_cancel]
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [(u i).norm_map]
      simpa only [c.unit,mul_one] using B.le_opNorm (ξ i)
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      simpa only [c.unit,mul_one] using ((X i).le_opNorm (ξ i)).trans
        (mul_le_mul_of_nonneg_right (hK i) (norm_nonneg _))
  simp only [LinearIsometryEquiv.inner_map_map] at h₁
  simpa only [sub_sub_cancel,sub_zero] using ((c.local_inner h ha hb).sub h₁).sub hh₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
