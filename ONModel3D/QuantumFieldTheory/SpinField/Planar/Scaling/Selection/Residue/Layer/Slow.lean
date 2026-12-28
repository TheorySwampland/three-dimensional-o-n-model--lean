module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.AnyOrder

/-! On a stationary sheet choose the reference whose magnetic
coordinates equal those of the measured point. The offset in the
high-order meeting is exactly zero. The measured increment is then
quadratic in the cost, excluding fast steps without a resolution. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Asymptotics Selection.Path
open scoped Topology

variable {X E V U H B Λ : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {h : X → H} {l : Filter ℕ}
    {x : ℕ → E} {w ε : ℕ → ℝ} {k : ℕ}

theorem Actual.slow [l.NeBot] (a : Actual S h l x w ε k B Λ)
    (hZ : AnalyticAt ℝ S.Z 0) (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (h₀ : ∀ᶠ z in 𝓝 0, h z = 0)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ n, 0 < w n) (hnext : (fun n => w (n+1)) =O[l] w) :
    ∀ᶠ n in l, w n < 2 * ε n := by
  obtain ⟨_,ψ,_,hd,hz,hψ⟩ := a.inverse hw hZ hdim
  have ht := hd.continuousAt.tendsto.comp a.near
  rw [hz] at ht
  obtain ⟨y,p,M,cut,layer,hM,hy,hm,he,hp⟩ := a.stationary _ ht (ht.eventually h₀)
  have hpos := Eventually.of_forall (f := l) hn
  have hs : Meet.Small l y w := ⟨hy,hw,hpos.mono fun _ hi => hi.le⟩
  let v := Meet.offset S.detector (fun n => (a.Y n).comp (a.φ n)) (S.Z ∘ ψ ∘ x)
  have hv : ∀ᶠ n in l, v n = 0 := by
    filter_upwards [a.near.eventually hψ,a.base] with n h₁ h₂
    unfold v
    rw [Meet.offset,Function.comp_apply,Function.comp_apply,
      FormalMultilinearSeries.comp_coeff_zero']
    have heq : S.detector (S.Z (ψ (x n)) - S.Z 0) =
        S.detector (origin (a.Y n) - S.Z 0) := h₁.trans h₂
    rw [map_sub,map_sub] at heq
    rw [map_sub,show S.detector (S.Z (ψ (x n))) = S.detector (origin (a.Y n))
      from sub_left_inj.mp heq]
    exact sub_self _
  obtain ⟨C,_,hb⟩ := (Meet.high_order (v := v) hs hpos (le_refl 1) (by decide)
    hM a.coordinates rfl hm he hp).2
  have hc := Column.of_jet a.near hw (fun i => (hn i).le) hnext a.injective a.upper
    a.lower a.first a.coordinates.column a.coordinates.center a.coordinates.inverse
    (Nat.succ_pos k) a.advance
  obtain ⟨c,hc',hl⟩ := (hc.motion hw hs.nonneg).lower
  have hC := hw.const_mul C
  rw [mul_zero] at hC
  filter_upwards [hb,hv,a.step,hl,hC.eventually_lt_const hc'] with n h₁ h₂ h₃ h₄ h₅
  have hle := (le_add_of_nonneg_left (norm_nonneg _)).trans h₁
  rw [Meet.jet,h₂,partialSum_zero,h₃,norm_zero,zero_pow (by decide : (1:ℕ)+1 ≠ 0),
    zero_add,sq,← mul_assoc] at hle
  exact lt_of_not_ge fun he => (mul_lt_mul_of_pos_right h₅ (hn n)).not_ge ((h₄ he).trans hle)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
