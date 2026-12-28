module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Step

/-! Recover the rank of the measured column from the physical raw response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Filter Module Asymptotics Meet Selection.Path Selection.Path.Series
open Residue (ReferenceData Observations)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {h : X → H} {l : Filter ℕ} {w ε : ℕ → ℝ}
    {Λ : Type*} {read : Λ → X} {channel : Λ → Λ}
    {raw : Family ℕ X V} {u : Family ℕ X X}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : V → G →L[ℝ] U} {M : V → G →L[ℝ] G} {C : V → G →L[ℝ] V}
    {t : FormalMultilinearSeries ℝ V (G →L[ℝ] U)}
    {m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)}
    {c : FormalMultilinearSeries ℝ V (G →L[ℝ] V)}
    {R : Family ℕ X (X →L[ℝ] G)} {d : ℕ → X}

open Move Secant

theorem origin_chain {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : Family ℕ X (G →L[ℝ] E)) (q : Family ℕ X (Y →L[ℝ] G))
    (n : ℕ) : origin ((p ⋄ q) n) = (origin (p n)).comp (origin (q n)) := by
  rw [origin,Series.chain,Series.diag,Finset.sum_range_one]
  rfl

theorem full_rank {B : Family ℕ X (G →L[ℝ] E)} (hb : Nondegenerate l B)
    (hr : Nondegenerate l R) : Nondegenerate l (B ⋄ R) := by
  obtain ⟨a,ha,h₁⟩ := hb
  obtain ⟨b,hb,h₂⟩ := hr
  refine ⟨b*a,mul_pos hb ha,?_⟩
  filter_upwards [h₁,h₂] with n h h' x
  rw [origin_chain,mul_assoc]
  exact (h' x).trans (mul_le_mul_of_nonneg_left (h _) hb.le)

theorem of_limit [FiniteDimensional ℝ G] {B : Family ℕ X (G →L[ℝ] E)} {J : G →L[ℝ] E}
    (hj : Function.Injective J)
    (ht : Tendsto (fun n => origin (B n)) l (𝓝 J)) : Nondegenerate l B := by
  obtain ⟨K,hK,h⟩ := J.injective_iff_antilipschitz.mp hj
  have h₀ : Nondegenerate l (fixed X J) :=
    ⟨K,hK,Eventually.of_forall fun _ x => ZeroHomClass.bound_of_antilipschitz J h x⟩
  exact h₀.of_limit (by simpa only [sub_self] using! (tendsto_const_nhds (x := J)).sub ht)

theorem injective [l.NeBot] {B : Family ℕ X (G →L[ℝ] E)} {J : G →L[ℝ] E}
    (hb : Nondegenerate l B) (ht : Tendsto (fun n => origin (B n)) l (𝓝 J)) :
    Function.Injective J := by
  have hi : Nondegenerate l (fixed X J) := hb.of_limit
    (by simpa only [sub_self] using! ht.sub_const J)
  obtain ⟨K,_,hk⟩ := hi
  obtain ⟨_,h₀⟩ := hk.exists
  intro x y hxy
  have h : ‖x-y‖ ≤ K * ‖J (x-y)‖ := h₀ (x-y)
  rwa [map_sub,hxy,sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at h

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    [CompleteSpace U] [l.NeBot]

/-- The true response proves that the stationary derivative is injective. Only the
projected response at the base and the physical velocity matrix need full rank. -/
theorem jacobian (ho : Observations l b F w h S.Z read channel raw u)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0) (hw : PositiveScale l w)
    (ht : HasFPowerSeriesAt A t (S.Z 0)) (hJ : Function.Injective (S.P.comp (A (S.Z 0))))
    (hu : BoundedCoeff l u) (hR : Nondegenerate l R)
    {B : Family ℕ X (X →L[ℝ] V)} (hB : BoundedCoeff l B)
    (hr : Modulo l w u (derivative (Move.read S.L raw) + (fixed X S.L ⋄ B) ⋄ derivative u)
      (atTable t (S.Z 0) raw ⋄ R)) : Function.Injective S.jacobian := by
  let J := fixed X S.P ⋄ atTable t (S.Z 0) raw
  have ht₀ := (ho.finite.first hz hd hZ 0).1
  have hi : Nondegenerate l J := by
    apply of_limit hJ
    have hv := (ContinuousLinearMap.compL ℝ G U E S.P).continuous.continuousAt.tendsto.comp
      (ht.analyticAt.continuousAt.tendsto.comp ht₀)
    refine hv.congr' ?_
    filter_upwards [origin_field ht ht₀] with n hn
    unfold J
    rw [origin_chain (X := X)]
    change S.P.comp (A (origin (raw n))) =
      S.P.comp (origin (substitute t (S.Z 0) (raw n)))
    rw [hn]
  have hf := adjust_factor (p := raw) (u := u) hB hw
  have hq := adjust_bounded ho.bounded hB hu
  have hh := corrected_response S.L hq ho.bounded hu hw hf hr
  have hp := Move.project S.P hh
  have hl := (full_rank hi hR).of_modulo hp.symm (hw.pos.mono fun _ h => h.le)
    hw.zero (ho.drift.flat hz hd 0 0 (Nat.zero_le _))
  exact injective hl (column_limit ho hz hd hZ hw.zero (factor_iff.mpr ⟨_,hf⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end
