module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Explicit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Potentials
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common moments and a potential for the explicit choice of the spin
translation differences. This choice works simultaneously for every
order and for adjacent cells of different widths. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Filter MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Meet.Reading (Hilbert)
open Spin (joint)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

/-- Free box estimates give one list of moment bounds along the chain. -/
theorem steady_tame {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {m L : ℕ} (h : Steady ν m L) :
    ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧ ∀ j, let r := Chain.radius m L j
      Tame ν.toMeasure B (fun σ => reading r σ - ∫ τ, reading r τ ∂ν.toMeasure) := by
  obtain ⟨C,hC,hm⟩ := prior_moment hν
  choose Z hZ using h
  refine ⟨fun k => max 1 (C*Z k),fun _ => le_trans zero_le_one (le_max_left _ _),fun j => ?_⟩
  let r := Chain.radius m L j
  let c := ∫ τ, reading r τ ∂ν.toMeasure
  obtain ⟨M,hM⟩ := (supported_reading r).bounded
  refine Tame.of_moment (C := fun k => C*Z k) ((supported_reading r).measurable.sub_const c)
    (B := M+|c|) (fun σ => (abs_sub _ _).trans (add_le_add (hM σ) le_rfl)) fun k hk => ?_
  exact (hm r k c hk).trans (mul_le_mul_of_nonneg_left (hZ k j) hC.le)

/-- Bound the first corner by its cell and the remaining corners by the ladder. -/
theorem gen_moment {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ (k : ℕ), 1 ≤ k → ∀ B : ℕ → ℝ,
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ : ℝ} (_ : Reported ν p P κ δ), δ ≤ δ₀ → 1 ≤ L →
      Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
      ∀ R : ℕ, 1 ≤ R →
        (∫ q, |lift (rung P (level ν L (gen L)) R) q|^k ∂joint (reader P) ν) ≤ M := by
  obtain ⟨δ₀,hδ₀,hstep⟩ := ladder hν
  obtain ⟨E,_,hgen⟩ := tame_family hν
  refine ⟨δ₀,hδ₀,fun κ hκ hκ' k hk B => ?_⟩
  obtain ⟨C,hC,d,hd,hstep⟩ := hstep k hk κ hκ hκ'
  let Q := C + (64*|Real.log κ| + (E k + B k))
  refine ⟨max 1 (Q^k),le_max_left _ _,?_⟩
  intro A _ _ _ _ L p P δ h hδ hL hr R hR
  let J := level ν L (gen L)
  let X := fun σ => cell L σ - J σ
  have ht : Tame ν.toMeasure (fun i => E i + B i) X := by
    have he : X = fun σ => cell L σ - reading L σ - flux (2*L+1) (gen L) σ +
        (reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) := funext fun σ => by
      simp only [X,J,level]
      ring
    rw [he]
    exact (hgen L hL).add hr
  have hJ : Centered L 7 (fun _ : Site → A => J) := supported_centered (supported_level (gen_supported L))
  let F := fun (x : Site → A) σ => cut P x 0 (fun _ => (R:ℤ)) σ - cut P x 0 (fun _ => 1) σ
  let G := fun (x : Site → A) σ => rung P J 1 x σ - X σ
  have hf : Local R F := (local_cut hκ h.floor hκ' (R := R) (v := 0) (b := fun _ => (R:ℤ))
      (fun j => ⟨by simp,le_rfl⟩)).sub
    (local_cut hκ h.floor hκ' (b := fun _ => 1) fun j => ⟨by simp,by simpa using hR⟩)
  obtain ⟨M,hM⟩ := ht.bounded
  have hg : Local (1+1+7) G :=
    (centered_rung h hJ 1).toLocal.sub ((local_spins ht.measurable hM).mono (Nat.zero_le _))
  have h₁ : extent P ν k F ≤ C := by
    have he := hstep h hδ 0 (R:ℤ) 1 R le_rfl hR
    rw [cap_full (fun j => by simp),cap_free (fun j => by simpa using hR)] at he
    have hz : (fun j : Fin 3 => (0:Site) j + ((1:ℕ):ℤ)) = fun _ => (1:ℤ) := by simp
    rw [hz] at he
    exact he.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by push_cast; linarith only [hd])))
  have h₂ : extent P ν k G ≤ 64*|Real.log κ| := by
    refine extent_bounded hg (fun x σ => ?_) hk
    simpa only [G,X,rung,Nat.cast_one,sub_sub_sub_cancel_right] using cut_cell hκ h.floor hκ' x σ
  have h₃ : extent P ν k (fun _ : Site → A => X) ≤ E k + B k := by
    rw [extent_spins ht.measurable]
    exact ht.size k hk
  have he : rung P J R = fun x σ => F x σ + (G x σ + X σ) := funext fun x => funext fun σ => by
    simp only [F,G,rung,Nat.cast_one]
    ring
  rw [← extent_power (centered_rung h hJ R).toLocal hk]
  refine (pow_le_pow_left₀ extent_nonneg (show extent P ν k (rung P J R) ≤ Q from ?_) k).trans (le_max_right _ _)
  rw [he]
  exact (extent_add hf hk).trans (add_le_add h₁ ((extent_add hg hk).trans (add_le_add h₂ h₃)))

/-- The explicit potential of a report. -/
@[expose] def layers {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {L : ℕ}
    {ν : ProbabilityMeasure Ω} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ} (h : Reported ν p P κ δ) :
    ∀ r, Word A r → ℝ :=
  canon h.entries_pos (truth h (gen L))

theorem gen_potential {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ (B : ℕ → ℝ) (k : ℕ), 0 < k →
      ∃ d > (0:ℝ), ∃ D > (0:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ : ℝ} (h : Reported ν p P κ δ),
        δ ≤ δ₀ → 1 ≤ L → Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
        Tendsto (fun R => h.vector (rung P (level ν L (gen L)) R)) atTop (𝓝 (truth h (gen L))) ∧
        Decays p (2*k) d D (layers h) ∧ ∀ hh : Homogeneous p, Potential hh (layers h) := by
  obtain ⟨δ₁,hδ₁,hmom⟩ := gen_moment hν
  obtain ⟨δ₂,hδ₂,hbud⟩ := budget hν
  obtain ⟨δ₃,hδ₃,hgau⟩ := gauge hν
  obtain ⟨δ₄,hδ₄,hcl⟩ := climb hν
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄),lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),?_⟩
  intro κ hκ hκ' B k hk
  obtain ⟨M,hM,h₁⟩ := hmom κ hκ hκ' (4*k) (by omega) B
  obtain ⟨d,hd,D,hD,h₂⟩ := hbud κ hκ hκ' k hk 7 M hM
  refine ⟨d,hd,D,hD,?_⟩
  intro A _ _ _ _ L p P δ h hδ hL ht
  simp only [le_min_iff] at hδ
  obtain ⟨⟨e₁,e₂⟩,e₃,e₄⟩ := hδ
  have hJ : Centered L 7 (fun _ : Site → A => level ν L (gen L)) := supported_centered (supported_level (gen_supported L))
  have hV : Tendsto (fun R => h.vector (rung P (level ν L (gen L)) R)) atTop (𝓝 (truth h (gen L))) :=
    tendsto_nhds_limUnder ((hcl κ hκ hκ').1 h e₄ hJ)
  have hf := h₂ h e₂ hJ hV (h₁ h e₁ hL ht)
  exact ⟨hV,hf,fun hh => hgau h e₃ hh _ (gen_supported L) hd hV (hf.mono (by omega) le_rfl le_rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
