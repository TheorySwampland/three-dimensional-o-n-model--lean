module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Trace

/-! The mixed triple dilation law fixes the scalar through each annular shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation extend)
open UniqueCFT.Rigidity.Ward (annulus annulus_paired Expands flow pairAt extendSlots nearby
  WardLaw triple_dilation pair_dilation Joint)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {χ : Vector → ℝ} {ρ T α : ℝ} (V : Spectrum s 3) (f : Seed v)
    {t : MvPowerSeries (Fin r) ℝ}
theorem extra_joint (W : (Fin r ⊕ Fin 2) → Label s) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (h : Available s)
    [Nontrivial (Fin q)] {y : UniqueCFT.Rigidity.Profile.Config (Option (Fin q))}
    (hy : y ∈ (separation (Option (Fin q))).region) : Joint (extra a M W φ q) y := by
  have : Nontrivial (Fin (q+1)) := (finSuccEquiv q).nontrivial
  refine ⟨extra_slots a M W φ y,fun c => ?_⟩
  have h₁ := relabel_region (finSuccEquiv q) hy
  rw [region_separated] at h₁
  have h₂ := (joint_at a M W φ h h₁).diff (c ∘ finSuccEquiv q)
  let F : UniqueCFT.Rigidity.Profile.Config (Option (Fin q)) × (Option (Fin q) → (Fin r ⊕ Fin 2) → Jet ℂ n) →L[ℝ]
      Region (q+1) × (Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) :=
    (ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj (finSuccEquiv q j.1,j.2)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.proj (finSuccEquiv q i)).comp (ContinuousLinearMap.snd ℝ _ _))
  exact DifferentiableAt.comp (g := Function.uncurry (mixed a M W φ (q+1))) (f := F) (y,c) h₂
    F.differentiableAt


local notation "Y" => labels p w (label V f)
local notation "φ" => lower a M ψ

theorem triple_series (h : Available s) (x : Vector) (hx : x ≠ 0) (y : Fin 2 → Jet ℂ n)
    (c : (Fin r ⊕ Fin 2) → Jet ℂ n) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ L : Spectrum s T, Expands
      (fun z => extra a M Y φ 2 (extend (pairAt x) z) (extendSlots ![spin r n y,c] (pad r n u)))
      fun (e : SpectrumLevel v T) z =>
        readBand ψ Y L ![spin r n y,c] 0 Δ y e (pairAt x) (Axis.table p w ψ u V f L e.1 z) := by
  obtain ⟨T₀,h₀⟩ := spin_series (q := 1) p w ψ u V f h ![spin r n y,c] 0 y rfl
    (K := {pairAt x}) isCompact_singleton (Set.singleton_subset_iff.mpr (pair_region hx))
  refine ⟨T₀,fun T hT L => ?_⟩
  obtain ⟨δ,C,hδ,h₁⟩ := (h₀ T hT L).expands (Set.mem_singleton _)
  refine ⟨δ,C,hδ,fun z hz hz' => ?_⟩
  have h₂ := h₁ z hz hz'
  change ‖incoming a M Y φ 2 (extend (pairAt x) (0+z))
    (extendSlots ![spin r n y,c] (pad r n u)) - _‖ ≤ _ at h₂
  rw [zero_add,incoming,restricted,trim_fixed _ _ rfl] at h₂
  exact h₂

theorem pair_annulus (h : Available s) (hχ : Cutoff χ ρ) {J : ℝ → Jet ℂ n}
    (hJ : ShellValue p V f w ψ u χ J) (L : Spectrum s T) (hd : Δ ≤ T)
    {x : Vector} (hx : x ≠ 0) (y : Fin 2 → Jet ℂ n)
    (c : (Fin r ⊕ Fin 2) → Jet ℂ n) (τ : ℝ) :
    readBand ψ Y L ![spin r n y,c] 0 Δ y (Axis.resonance v T) (pairAt x)
        (annulus χ (Axis.table p w ψ u V f L Δ) τ) =
      J τ * mixed a M Y φ 2 (pairAt x) ![spin r n y,c] :=
  (spin_annulus (q := 1) p V f h hχ hJ L hd (pair_region hx) ![spin r n y,c] 0 y τ).trans
    (scalar_slot φ Y _ _ 0 y _ rfl)

variable {V f}
local notation "D" => generator w t φ

set_option maxHeartbeats 1200000 in
theorem shell_add (hu : Moves a M w ψ u) (hp : Prepared a V f t α)
    (hχ : Cutoff χ ρ) {J : ℝ → Jet ℂ n} (hJ : ShellValue p V f w ψ u χ J)
    (hk : WardLaw D (extra a M Y φ 2)) (hk₂ : WardLaw D (mixed a M Y φ 2))
    {x₀ : Vector} (hx₀ : x₀ ≠ 0) (y : Fin 2 → Jet ℂ n) (c : (Fin r ⊕ Fin 2) → Jet ℂ n)
    (hunit : IsUnit (mixed a M Y φ 2 (pairAt x₀) ![spin r n y,c])) (s₀ τ : ℝ) :
    J (s₀ + τ) = J s₀ + J τ := by
  let x := Real.exp (-s₀) • x₀
  have hx : x ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hx₀
  let x' := Real.exp s₀ • x
  have hx' := smul_ne_zero (Real.exp_pos s₀).ne' hx
  let y' := flow (spinRate φ t) s₀ y
  let c' := flow D s₀ c
  have hf : flow D s₀ (spin r n y) = spin r n y' := (spin_flow _ _ _ _).symm
  obtain ⟨T₁,h₁⟩ := triple_series (a := a) (M := M) (w := w) (ψ := ψ) (u := u) p V f hp.available x' hx' y c
  obtain ⟨T₂,h₂⟩ := triple_series (a := a) (M := M) (w := w) (ψ := ψ) (u := u) p V f hp.available x hx y' c'
  let T := max 3 (max T₁ T₂)
  obtain ⟨L⟩ := hp.available.2 T (le_max_left _ _)
  have hT : Δ ≤ T := (hp.lower.trans hp.upper).trans (le_max_left _ _)
  let C₀ := channels p hu hp L
  have hv : D (pad r n u) = 0 := by
    rw [generator,both_pad,velocity_rate hu,map_zero]
  have hg := spin_continuous (ψ := ψ) (w := w) (u := u) p V f hp.available L
  have h₃ := annulus_paired hχ hg hg
    (readBand ψ Y L ![spin r n y,c] 0 Δ y (Axis.resonance v T) (pairAt x'))
    (readBand ψ Y L ![spin r n y',c'] 0 Δ y' (Axis.resonance v T) (pairAt x))
    (s := s₀) (fun z hz => ?_) τ
  · rw [map_sub,pair_annulus p V f hp.available hχ hJ L hT hx' y c (s₀ + τ),
      pair_annulus p V f hp.available hχ hJ L hT hx' y c s₀,
      pair_annulus p V f hp.available hχ hJ L hT hx y' c' τ,← sub_mul] at h₃
    have hpair := pair_dilation hk₂ (fun _ hy => joint_at a M Y φ hp.available
      (region_separated (q := 2) ▸ hy)) hx (spin r n y) c s₀
    rw [hf] at hpair
    have hX := hunit
    have xx : Real.exp s₀ • x = x₀ := by rw [show x = _ from (rfl : x = Real.exp (-s₀) • x₀),smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
    rw [← xx] at hX
    have h₄ := congrArg (fun z : Jet ℂ n => Real.exp (-6*s₀) • z) h₃
    rw [smul_smul,← Real.exp_add,show -6*s₀ + 6*s₀ = 0 by ring,Real.exp_zero,one_smul] at h₄
    apply sub_eq_iff_eq_add'.mp
    apply hX.mul_right_cancel
    refine h₄.trans ?_
    conv_rhs => rw [hpair]
    exact (mul_smul_comm _ _ _).symm
  have ha := h₁ _ ((le_max_left _ _).trans (le_max_right _ _)) L
  have hb := h₂ _ ((le_max_right _ _).trans (le_max_right _ _)) L
  refine C₀.extract (smul_ne_zero (Real.exp_pos _).ne' hz) hz
    (Expands.smul (L := fun e => readBand ψ Y L ![spin r n y,c] 0 Δ y e (pairAt x')) ha (Real.exp (9*s₀))) hb ?_
  have ht : Tendsto (fun N : ℕ => C₀.r^N • z) atTop (𝓝 0) := by
    simpa using! (tendsto_pow_atTop_nhds_zero_of_lt_one C₀.ratio.1.le C₀.ratio.2).smul_const z
  filter_upwards [ht.eventually (eventually_ne_nhds hx.symm)] with N hN
  rw [smul_comm (C₀.r^N) (Real.exp s₀)]
  have hd := triple_dilation hk (fun _ hy => extra_joint Y φ hp.available hy)
    hv hx (smul_ne_zero (pow_ne_zero _ C₀.ratio.1.ne') hz) hN (spin r n y) c s₀
  rw [hf] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
