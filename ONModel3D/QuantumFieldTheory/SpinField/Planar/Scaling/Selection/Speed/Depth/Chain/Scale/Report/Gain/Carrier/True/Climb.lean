module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The limit of the corner combinations of the central cell, after a
function of the central spins is subtracted. Bounded moments of the
subtracted combinations give one exponential budget for the canonical
layers of the limit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Filter Function MeasureTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Sensor)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal Topology
local notation "Ω" => SpinConfiguration 2

/-- The corner combination of the origin with far corner R, less J. -/
@[expose] def rung {A : Type} [Fintype A] {L : ℕ} (P : Sensor A 0 L) (J : Ω → ℝ) (R : ℕ)
    (x : Site → A) (σ : Ω) : ℝ := cut P x 0 (fun _ => (R:ℤ)) σ - J σ

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L K : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ} {J : Ω → ℝ}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Centered.mono {m n : ℕ} {H : (Site → A) → Ω → ℝ} (h : Centered L m H) (hm : m ≤ n) :
    Centered L n H :=
  ⟨h.toLocal.mono hm,fun w _ _ hx => h.spins w fun z hz => hx z
    (Stress.Fixed.Construction.Mesh.Root.Block.mem_region.mpr (Critical.Cut.box_subset hm
      (Stress.Fixed.Construction.Mesh.Root.Block.mem_region.mp hz)))⟩

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Centered.sub {n : ℕ} {F H : (Site → A) → Ω → ℝ} (hF : Centered L n F) (hH : Centered L n H) :
    Centered L n fun w σ => F w σ - H w σ :=
  ⟨hF.toLocal.sub hH.toLocal,fun w _ _ hx => by rw [hF.spins w hx,hH.spins w hx]⟩

omit [Nonempty A] in
theorem centered_rung (h : Reported ν p P κ δ) (hJ : Centered L K fun _ : Site → A => J) (R : ℕ) :
    Centered L (R+1+K) (rung P J R) :=
  ((centered_cut h.positive h.floor h.one (v := 0) (b := fun _ => (R:ℤ)) (R := R) fun j =>
    ⟨by simp,le_rfl⟩).mono (by omega)).sub (hJ.mono (by omega))

theorem rung_sub (h : Reported ν p P κ δ) (hJ : Centered L K fun _ : Site → A => J) (R S : ℕ) :
    h.vector (rung P J S) - h.vector (rung P J R) =
      h.vector fun x σ => cut P x 0 (cap 0 (S:ℤ) S) σ - cut P x 0 (fun _ => (R:ℤ)) σ := by
  have h₁ := (centered_rung h hJ S).toLocal.mono (show S+1+K ≤ S+R+1+K by omega)
  have h₂ := (centered_rung h hJ R).toLocal.mono (show R+1+K ≤ S+R+1+K by omega)
  rw [← h.vector_sub h₁ h₂]
  have hc : cap 0 (S:ℤ) S = fun _ => (S:ℤ) := funext fun j => by simp [cap]
  rw [hc]
  exact congrArg h.vector (funext fun x => funext fun σ => by unfold rung; ring)

end

theorem limit_moment {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {X : ℕ → Hilbert p} {Y : Hilbert p} {k : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (ht : Tendsto X atTop (𝓝 Y))
    (h : ∀ᶠ n in atTop, MemLp (X n) k p.toMeasure ∧ lpNorm (X n) k p.toMeasure ≤ D) :
    MemLp Y k p.toMeasure ∧ lpNorm Y k p.toMeasure ≤ D := by
  have hb : eLpNorm Y k p.toMeasure ≤ ENNReal.ofReal D :=
    eLpNorm_le_of_tendstoInMeasure (h.mono fun n hn => by
      rw [← ENNReal.ofReal_toReal hn.1.ne,toReal_eLpNorm]
      exact ENNReal.ofReal_le_ofReal hn.2) (tendstoInMeasure_of_tendsto_Lp ht)
        fun _ => (Lp.memLp _).aestronglyMeasurable
  refine ⟨hb.trans_lt ENNReal.ofReal_lt_top,?_⟩
  rw [← toReal_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hD)

/-- All moments of the distance from the limit are exponentially small. -/
theorem climb {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
      (∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {L K : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ' : ℝ} (h : Reported ν p P κ δ') {J : Ω → ℝ},
        δ' ≤ δ → Centered L K (fun _ : Site → A => J) →
        ∃ V, Tendsto (fun R => h.vector (rung P J R)) atTop (𝓝 V)) ∧
      ∀ k : ℕ, 2 ≤ k → ∃ C > (0:ℝ), ∃ d > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {L K : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ' : ℝ} (h : Reported ν p P κ δ') {J : Ω → ℝ}
        {V : Hilbert p}, δ' ≤ δ → Centered L K (fun _ : Site → A => J) →
        Tendsto (fun R => h.vector (rung P J R)) atTop (𝓝 V) → ∀ R : ℕ, 1 ≤ R →
        MemLp (V - h.vector (rung P J R) : Hilbert p) k p.toMeasure ∧
          lpNorm (V - h.vector (rung P J R) : Hilbert p) k p.toMeasure ≤ C*exp (-(d*R)) := by
  obtain ⟨δ,hδ,hx⟩ := ladder hν
  refine ⟨δ,hδ,fun κ hκ hκ' => ?_⟩
  have hstep (k : ℕ) (hk : 2 ≤ k) : ∃ C > (0:ℝ), ∃ d > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {L K : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ' : ℝ} (h : Reported ν p P κ δ') {J : Ω → ℝ},
        δ' ≤ δ → Centered L K (fun _ : Site → A => J) → ∀ R S : ℕ, 1 ≤ R → R ≤ S →
        MemLp (h.vector (rung P J S) - h.vector (rung P J R) : Hilbert p) k p.toMeasure ∧
          lpNorm (h.vector (rung P J S) - h.vector (rung P J R) : Hilbert p) k p.toMeasure ≤
            C*exp (-(d*R)) := by
    obtain ⟨C,hC,d,hd,hl⟩ := hx k (by omega) κ hκ hκ'
    refine ⟨C,hC,d,hd,?_⟩
    intro A _ _ _ _ L K p P δ' h J hδ' hJ R S hR hRS
    have hc : cap 0 (S:ℤ) R = fun _ => (R:ℤ) := funext fun j => by
      simp only [cap,Pi.zero_apply,zero_add]
      exact min_eq_left (by exact_mod_cast hRS)
    have hloc : Local S fun (x : Site → A) σ => cut P x 0 (cap 0 (S:ℤ) S) σ -
        cut P x 0 (fun _ => (R:ℤ)) σ :=
      (local_cut hκ h.floor hκ' fun j => ⟨by simp,min_le_right _ _⟩).sub
        (local_cut hκ h.floor hκ' fun j => ⟨by simp,by exact_mod_cast hRS⟩)
    rw [rung_sub h hJ]
    obtain ⟨h₁,h₂⟩ := h.vector_moment hloc (show 0 < k by omega)
    refine ⟨h₁,le_trans ?_ (hl h hδ' 0 (S:ℤ) R S hR hRS)⟩
    rw [hc]
    refine (pow_le_pow_iff_left₀ lpNorm_nonneg extent_nonneg (show k ≠ 0 by omega)).mp ?_
    rw [extent_power hloc (show 0 < k by omega)]
    exact h₂
  refine ⟨?_,fun k hk => ?_⟩
  · intro A _ _ _ _ L K p P δ' h J hδ' hJ
    obtain ⟨C,hC,d,hd,hl⟩ := hstep 2 le_rfl
    have hz : Tendsto (fun R : ℕ => C*exp (-(d*R))) atTop (𝓝 0) := by
      have h₁ : Tendsto (fun R : ℕ => d*(R:ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hd
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).const_mul C
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
    obtain ⟨R,hR⟩ := ((hz.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
    refine ⟨R,fun S hS => ?_⟩
    rw [dist_eq_norm]
    obtain ⟨_,h₂⟩ := hl h hδ' hJ R S hR.2 hS
    rw [← toReal_eLpNorm] at h₂
    exact lt_of_le_of_lt h₂ hR.1
  · obtain ⟨C,hC,d,hd,hl⟩ := hstep k hk
    refine ⟨C,hC,d,hd,?_⟩
    intro A _ _ _ _ L K p P δ' h J V hδ' hJ ht R hR
    refine limit_moment (by positivity) (ht.sub_const _) ?_
    filter_upwards [eventually_ge_atTop R] with S hS
    exact hl h hδ' hJ R S hR hS

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
