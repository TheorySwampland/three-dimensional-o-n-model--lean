module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Ready

/-! Choose a Fourier expansion with fixed price before evaluating
the gap correction. This does not impose any particular presentation
of the update used to construct the stationary branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready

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
    {Δ σ u r t C D α : ℝ} {K : Reference.Channel (width m) A}
    {P : Fourier m A Θ Δ C} {mark : Fin 2 → A → ℝ}

theorem support (hc : Meet.Mixing.Interior K) (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t < 1/2)
    (hp : P.Realizes K mark r) : Central m (Local.border m t) (rule hc) := by
  intro i w v hw
  ext a
  change (rule hc 0 w).mass a = (rule hc 0 v).mass a
  rw [expand hc hp,expand hc hp]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
  refine congrArg (_ * ·) (prod_congr rfl fun k _ => ?_)
  have hk := (mem_filter.mp (mem_powerset.mp s.property (site_mem s.val k))).2.trans hrt
  rw [hw _ (by rw [Local.exact_radius m (hr.trans hrt) ht]; exact Local.site_radius hk)]

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η : Wide}
    (X : High.Supply κ Q Δ p d u η) {β : ℕ}

theorem fixed_cost (hβ : X.F.period = width β) (hr : 0 ≤ r) (hrt : r < t) (ht : t < u)
    (hC : 0 < C) (R : Replacement X.F u Δ σ) (mark : Fin 2 → A → ℝ)
    (hΔ : 0 ≤ Δ) (hσ : 0 < σ) (hs : Δ+4*σ < 3/2)
    (hη : Placement.loss X.F η.val ≤ σ) (H : ℝ) :
    ∃ D G : ℝ, ∀ᶠ N : ℕ in atTop,
      let m := level X β N
      ∀ K : Reference.Channel (width m) A, Meet.Mixing.Interior K → Expansion K mark Δ C r →
      ∃ (_ : Physical.Block X.F m u t) (Θ : Type) (_ : Fintype Θ) (S : Step X.F u Δ σ m A Θ),
        S.op = R ∧ S.mark = mark ∧ S.η = η ∧ S.r = r ∧ S.C = C ∧
        1 ≤ S.clearance ∧ S.weights.Realizes K S.mark S.r ∧ S.Estimate D (Δ+3*σ) ∧
        Gap.price S D H (Δ+3*σ) = G := by
  obtain ⟨c,hc,h₁,h₂,h₃⟩ := Report.fraction X.h.upper (hrt.trans ht) (show (0:ℝ)<1 from one_pos)
  obtain ⟨D,hD⟩ := R.uniform mark
  let G := max (C * max 1 ‖mark‖)
    (2*(C * D * H * (c / X.F.ratio.val)^(-(Δ+3*σ))))
  have hm := tendsto_inv_atTop_zero.comp (level_limit X hβ)
  have hv := (hm.mul_const u).eventually_le_const
    (show (0:ℝ)*u < u-t by rw [zero_mul]; exact sub_pos.mpr ht)
  refine ⟨D,G,?_⟩
  filter_upwards [hm.eventually_le_const hc,hv,eventually_gt_atTop 0] with N hh hv hN
  intro m K hi he
  have hu := (by norm_num : (0:ℝ) ≤ 1/3).trans X.h.lower
  have hl : (width m:ℝ) = X.F.period^((X.F.long*N:ℕ):ℤ) := by
    rw [level_eq X hβ hN,zpow_natCast,pow_mul]
    rfl
  let g : Grading X.F m := ⟨⟨_,hl⟩,X.large,c,h₁,hh⟩
  have hb : t + (tile X.F m 0).val*u ≤ u := by
    rw [Report.tile_zero]
    exact add_le_of_le_sub_left hv
  obtain ⟨Θ,_,P,hP⟩ := Report.fourier hi hr hC he
  let S : Step X.F u Δ σ m A Θ :=
    ⟨η,mark,r,1,C,hC,X.h.fit.one,g,⟨hu,X.h.upper,by linarith only [X.h.upper],h₂,h₃⟩,P,R⟩
  exact ⟨⟨g,hu,X.h.upper,hb⟩,Θ,inferInstance,S,rfl,rfl,rfl,rfl,rfl,le_rfl,hP,
    S.estimate hD hΔ hσ.le hs hη,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready
end
