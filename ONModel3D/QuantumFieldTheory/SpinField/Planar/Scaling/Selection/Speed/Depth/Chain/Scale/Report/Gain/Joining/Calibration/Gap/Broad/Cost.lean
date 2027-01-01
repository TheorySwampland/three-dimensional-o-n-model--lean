module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready.Step

/-! Choose a Fourier expansion with fixed price before evaluating
the gap correction. This does not impose any particular presentation
of the update used to construct the stationary branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Finset Filter Network Network.Flow
open Network.Eliminate (low)
open Letter.Period.Magnetic
open Report (Step Grading Replacement Fourier tile Active site site_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration (level level_eq)
open Acceleration.Menu (level_limit)
open Carrier.Spin (Central)
open Meet.Terminal (rule)
open scoped Classical Topology

variable {A Θ : Type} [Fintype A] [Fintype Θ] {m : ℕ}
    {v₀ Δ σ u r t C D α : ℝ} {K : Reference.Channel (width m) A}
    {P : Fourier m A Θ Δ C} {mark : Fin 2 → A → ℝ}

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η : Wide}
    (X : High.Supply κ Q Δ p d u η) {β : ℕ}

theorem fixed_cost (W : Width X.F u v₀) (hβ : X.F.period = width β) (hr : 0 ≤ r) (hrt : r < t) (ht : t < u)
    (hC : 0 < C) (R : Replacement X.F u Δ σ) (mark : Fin 2 → A → ℝ)
    (hΔ : 0 ≤ Δ) (hσ : 0 < σ) (hs : Δ+4*σ < 3/2)
    (hη : Placement.loss X.F η.val ≤ σ) (H : ℝ) :
    ∃ D G : ℝ, ∀ᶠ N : ℕ in atTop,
      let m := level X β N
      ∀ K : Reference.Channel (width m) A, Meet.Mixing.Interior K → Expansion K mark Δ C r →
      ∃ (_ : Buffer X.F m u v₀ t) (Θ : Type) (_ : Fintype Θ) (S : Step X.F u Δ σ m A Θ),
        S.op = R ∧ S.mark = mark ∧ S.η = η ∧ S.r = r ∧ S.C = C ∧
        2 ≤ S.clearance ∧ S.weights.Realizes K S.mark S.r ∧ S.Estimate D (Δ+3*σ) ∧
        Gap.price S D H (Δ+3*σ) = G := by
  obtain ⟨c,hc,h₁,h₂,h₃⟩ := Report.fraction X.h.upper (hrt.trans ht) (show (0:ℝ)<2 from zero_lt_two)
  obtain ⟨D,hD⟩ := R.uniform mark
  let G := max (C * max 1 ‖mark‖)
    (2*(C * D * H * (c / X.F.ratio.val)^(-(Δ+3*σ))))
  have hm := tendsto_inv_atTop_zero.comp (level_limit X hβ)
  have hv := (hm.mul_const u).eventually_le_const
    (show (0:ℝ)*u < u-t by rw [zero_mul]; exact sub_pos.mpr ht)
  have hw := (hm.mul_const (X.F.ratio.val*u)).eventually_le_const
    (show (0:ℝ)*(X.F.ratio.val*u) < u-t by rw [zero_mul]; exact sub_pos.mpr ht)
  have h₁' := (hm.mul_const X.F.ratio.val).eventually_le_const
    (show (0:ℝ)*X.F.ratio.val < 1 by rw [zero_mul]; exact one_pos)
  refine ⟨D,G,?_⟩
  filter_upwards [hm.eventually_le_const hc,hv,hw,h₁',eventually_gt_atTop 0] with N hh hv hw hw' hN
  intro m K hi he
  have hu := (by norm_num : (0:ℝ) ≤ 1/3).trans X.h.lower
  have hl : (width m:ℝ) = X.F.period^((X.F.long*N:ℕ):ℤ) := by
    rw [level_eq X hβ hN,zpow_natCast,pow_mul]
    rfl
  let g : Grading X.F m := ⟨⟨_,hl⟩,X.large,c,h₁,hh⟩
  have hb : t + (tile X.F m 0).val*u ≤ u := by
    rw [Report.tile_zero]
    exact add_le_of_le_sub_left hv
  have hb' : t + (tile X.F m 1).val*u ≤ u := by
    rw [Buffer.ratio, Report.tile_zero, mul_assoc]
    exact add_le_of_le_sub_left hw
  have hb₁ : (tile X.F m 1).val ≤ 1 := by
    rw [Buffer.ratio,Report.tile_zero]
    exact hw'
  obtain ⟨Θ,_,P,hP⟩ := Report.fourier hi hr hC he
  let S : Step X.F u Δ σ m A Θ :=
    ⟨η,mark,r,2,C,hC,X.h.fit.one,g,⟨hu,X.h.upper,by linarith only [X.h.upper],h₂,h₃⟩,P,R⟩
  exact ⟨⟨⟨g,hu,X.h.upper,hb⟩,W,hb₁,hb'⟩,Θ,inferInstance,S,rfl,rfl,rfl,rfl,rfl,le_rfl,hP,
    S.estimate hD hΔ hσ.le hs hη,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
