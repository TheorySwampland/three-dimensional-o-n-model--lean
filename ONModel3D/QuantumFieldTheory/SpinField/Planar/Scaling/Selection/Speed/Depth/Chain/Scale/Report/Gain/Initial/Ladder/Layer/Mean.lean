module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Layer.Load
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mean local prediction gap over independent heights, for every
fixed bounded factor and every fixed bounded additional weight. The
number of bands and the tolerance precede the number of cells and the
bounds of the profile. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Equator.Window
open Recovery.Letter.Window (Near)
open Recovery.Letter.Height
open Mesh.Height.Minimum (cube mem_cube)
open Block.Band (info Offered margin)
open Block (center width)
open scoped ENNReal Topology Classical

variable {I : Type} [Fintype I] {n L : ℕ} {c v : Site} {C : Near × I → Finset Site}
    {tag : Near × I → Bool} {m δ : ℝ} {ν : Mesh.Grid.Law} {M K : ℝ} {J : Finset Site} {E : ℝ≥0∞}
    {κ g : Site → ℝ}

private theorem loaded_square (h : Test n c L v C tag) (hJ : J ∈ Block.pinsets v) (hL : 1 ≤ L)
    (hm : 1 ≤ m) (hd : δ ∈ Set.Ioc (0:ℝ) 1) (hM : 3 ≤ M) (hl : 1 / M ≤ δ) (hK : 1 ≤ K)
    (hκ : ∀ x, κ x ∈ Set.Icc 1 K) (hg : ∀ x, g x ∈ Set.Icc 0 (K*m))
    (hv : volume (base (Near × I) δ) ≤ 2)
    (hs : Offered ν n (K*M+K) (margin n) m (width L) E)
    {f : (Near → I → unitInterval) → ℝ} (hf : Gap.Report.Test f 2)
    (hp : ∀ e, ENNReal.ofReal (f e ^ 2) ≤ 2 * (E +
      info ν c L v J false (loaded κ g (panel C tag m e false)) +
      info ν c L v J true (loaded κ g (panel C tag m e true)))) :
    ENNReal.ofReal ((∫ e, f e ∂Measure.pi fun _ : Near =>
      (volume : Measure (I → unitInterval))) ^ 2) ≤ 2 * (E + E + E) * 2 := by
  obtain ⟨F,hF,hout,hin,he⟩ := uniform (hf.1.pow_const 2).ennreal_ofReal
  refine (Mesh.Height.Distance.second_mean hf).trans ?_
  rw [← he]
  refine h.integrate hd.1.le hv hF (fun a ha => ?_)
  have hb (b : Bool) := loaded_side h hJ hL hm hd hM hl hK hκ hg hs ha b
  refine Block.append_estimate
    (hF.comp (measurable_const.add (measurable_shift c L v C tag δ))) (hb false) (hb true) ?_
  intro u _ t _
  have hall (a : Near × I → ℝ) : F a ≤ 2 * (E +
      info ν c L v J false (loaded κ g (table C tag m a false)) +
      info ν c L v J true (loaded κ g (table C tag m a true))) := by
    by_cases ha : a ∈ cube (Near × I)
    · rw [hin a ha]
      exact hp (fun x i => ⟨a (x,i),mem_cube.mp ha (x,i)⟩)
    · rw [hout a ha]
      exact bot_le
  simpa only [Function.comp_apply,Pi.add_apply,loaded_info h,half_left,half_right] using
    hall (a + shift c L v C tag δ (Fin.append u t))

private theorem root_small {ξ a : ℝ} (hξ : 0 < ξ)
    (h : let E := ENNReal.ofReal (ξ^2/12)
         ENNReal.ofReal (a^2) ≤ 2 * (E + E + E) * 2) : a ≤ ξ := by
  have he : ENNReal.ofReal (a^2) ≤ ENNReal.ofReal (ξ^2) := by
    refine h.trans_eq ?_
    conv_rhs => rw [show ξ^2 = 12*(ξ^2/12) by ring,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12)]
    norm_num
    ring
  have hs := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ξ)).mp he
  exact (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_pos hξ))

theorem loaded_mean {ν : Mesh.Grid.Law} (ha : Ramp.Shell.Average ν) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (n : ℕ) (ε : ℝ), 0 < n ∧ 0 < ε ∧ ∀ K : ℝ, 1 ≤ K → ∀ (I : Type) [Fintype I],
      ∀ᶠ m : ℝ in atTop, ∀ᶠ L : ℕ in atTop,
        ∀ {c v : Site} {J : Finset Site} {C : Near × I → Finset Site}
          {tag : Near × I → Bool}, J ∈ Block.pinsets v → Test n c L v C tag →
        ∀ {κ g : Site → ℝ}, (∀ x, κ x ∈ Set.Icc 1 K) → (∀ x, g x ∈ Set.Icc 0 (K*m)) →
        ∀ f : (Near → I → unitInterval) → ℝ, Gap.Report.Test f 2 →
          (∀ e, ENNReal.ofReal (f e ^ 2) ≤ 2 * (ENNReal.ofReal ε +
            info ν c L v J false (loaded κ g (panel C tag m e false)) +
            info ν c L v J true (loaded κ g (panel C tag m e true)))) →
          (∫ e, f e ∂Measure.pi fun _ : Near => (volume : Measure (I → unitInterval))) ≤ ξ := by
  obtain ⟨n,hn,h⟩ := ha
  have hp : 0 < ξ^2 / 12 := by positivity
  refine ⟨n,_,hn,hp,fun K hK I _ => ?_⟩
  obtain ⟨δ,M,hd,hM,hl,hv⟩ := choose_span (Near × I)
  have hM' : 1 ≤ K*M+K := by
    have := mul_nonneg (zero_le_one.trans hK) (show 0 ≤ M by linarith only [hM])
    linarith only [this,hK]
  obtain ⟨A,_,hk⟩ := h (K*M+K) hM' (margin n) (Block.Band.margin_pos _)
  have ht : Tendsto (fun m : ℝ => A / m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop 1,hk,ht.eventually_le_const hp] with m hm hB he
  have hw : Tendsto Block.width atTop atTop :=
    tendsto_atTop_mono (fun L => by change L ≤ 2*L+1; omega) tendsto_id
  filter_upwards [eventually_ge_atTop 1,hw.eventually hB] with L hL hA
  intro c v J C tag hJ hT κ g hκ hg f hf hfg
  refine root_small hξ (loaded_square hT hJ hL hm hd hM hl hK hκ hg hv ?_ hf hfg)
  intro y σ q hq N h1 h2 P Q R S hP hQ hr hR hs hS a b d Y hL hY
  exact (hA y σ q hq N h1 h2 P Q R S hP hQ hr hR hs hS a b d Y hL hY).trans
    (ENNReal.ofReal_le_ofReal he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
