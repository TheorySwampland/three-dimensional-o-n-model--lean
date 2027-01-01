module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Stamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Gauge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Recover the magnetic dimension at the moving table from two
ordinary calibration pairs. Their units are tuned at the same period
as the perturbed chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Network Network.Flow Network.Flow.Slot Filter
open Critical.Interaction (Kernel UnitTwoPoint)
open Mark (Space Agrees moment)
open Network.Eliminate (low)
open scoped Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {u γ a : ℝ}
    {η : Wide} {o : F.Tables} {h : Room F u η γ} {v : Table.Map F.Tone}
    {K : Kernel 2} {δ : ℝ}

omit [Fintype κ] in
theorem pair_tuned (p : Placement F u) (i : Fin 2) :
    F.Tuned (F.gaugePair F.long i) := by
  obtain ⟨m,hm⟩ := p.lattice
  let x := if i = 0 then F.ends.unit else F.finer F.long * F.ends.unit
  have hx : ∃ n : ℤ, x.val = F.period^n := by
    unfold x
    split
    · exact ⟨m,hm⟩
    refine ⟨-(F.long:ℤ)+m,?_⟩
    rw [spacing_mul,zpow_add₀ F.period_pos.ne',zpow_neg,zpow_natCast,hm]
    rfl
  obtain ⟨n,hn⟩ := hx
  change F.Tuned (Frame.couple x F.ends.unit)
  intro j
  change Fin 2 at j
  fin_cases j
  · exact tuned_of_power F hn
  exact tuned_of_power F hm

theorem pair_read (t : Interpret.Stamp h a o v) (p : Placement F u)
    (hL : Agrees t.L K δ) (hs : Mobius.Table.Symmetric K) (hp : UnitTwoPoint K δ)
    (i : Fin 2) :
    weight a t.V (F.gaugePair F.long i) =
      (if i = 0 then F.ends.unit else F.finer F.long * F.ends.unit).val^δ *
        F.ends.unit.val^δ := by
  let x := if i = 0 then F.ends.unit else F.finer F.long * F.ends.unit
  have hx : x.val ≤ F.ends.unit.val := by
    unfold x
    split
    · exact le_rfl
    exact mul_le_of_le_one_left F.ends.unit.property.le (F.finer_le _)
  have hb := mul_le_mul_of_nonneg_left hx h.fit.pos.le
  have hc : Legal F.protect F.ratio.val (F.gaugePair F.long i).2 :=
    Frame.couple_legal (a := x) (b := F.ends.unit) (by linarith only [h.fit.tiny,hb])
  have hz : count (F.gaugePair F.long i).2 = 0 :=
    Finset.sum_eq_zero fun j _ => Frame.couple_plain _ _ j
  rw [weight,hz,pow_zero,one_mul,t.b.state_eq t.L t.D t.printed hc (pair_tuned p i),
    t.b.plain t.L t.D h.fit hc (Frame.couple_plain x F.ends.unit)]
  exact pair hL hs hp x F.ends.unit

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

theorem sensor : ∀ᶠ v in 𝓝 X.base, ∀ t : Interpret.Stamp X.h X.m.a X.o v,
    ∀ {K : Kernel 2} {δ : ℝ}, Agrees t.L K δ → Mobius.Table.Symmetric K →
      UnitTwoPoint K δ → factor X.o η v = X.F.ratio.val^δ ∧ dimension X.o η v = δ := by
  filter_upwards [factor_formula X.o η X.valid.paid] with v hv t K δ hL hs hp
  have hf : factor X.o η v = X.F.ratio.val^δ := by
    rw [hv,t.reads,pair_read t X.c hL hs hp,pair_read t X.c hL hs hp,
      ite_eq_left rfl,ite_eq_right (by decide : (1:Fin 2) ≠ 0)]
    have hu := Real.rpow_pos_of_pos X.F.ends.unit.property δ
    have hb := pow_pos X.F.period_pos X.F.long
    have he := Real.rpow_pos_of_pos hb δ
    rw [spacing_mul,Real.mul_rpow (X.F.finer _).property.le X.F.ends.unit.property.le]
    change _ / (((X.F.period^X.F.long)⁻¹)^δ * _ * _) = (X.F.period^X.F.long)^δ
    rw [Real.inv_rpow hb.le]
    field_simp
  have hB : 1 < X.F.ratio.val := one_lt_pow₀ X.F.period_gt X.F.long_pos
  refine ⟨hf,?_⟩
  rw [dimension,hf,Real.log_rpow X.F.ratio.property,
    mul_div_cancel_right₀ _ (Real.log_pos hB).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
