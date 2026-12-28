module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Replica
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Atom

/-! Identify the first magnetic singlet from the neutral cone and
the dipole spectral test. Positivity of the projected generators is
deduced from finite critical XY laws. Only one physical space at a
time is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open Selection.Threshold Critical Filter MeasureTheory
open Mirror (singlet Packet Image)
open Crossing (Spectrum)
open scoped InnerProductSpace Topology

/-- Simultaneous radial Gram limits of finite free-lattice readings
in the inner and reflected outer position. -/
structure Projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) where
  Index : Type
  limit : Filter Index
  active : limit.NeBot
  volume : Index → Finset Site
  exhaust : Tendsto volume limit atTop
  inside : ∀ i, ↥S → Replica.Table ↥(volume i)
  outside : ∀ i, ↥S → Replica.Table ↥(volume i)
  gram : ∀ x y : ↥S, Tendsto (fun i => Replica.pairing (inside i x) (outside i y))
    limit (𝓝 ⟪(x:E),(y:E)⟫_ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ProperCone ℝ E} {S : Set E} {M Δ d e : ℝ}

theorem Projection.acute (p : Projection S) (hg : Generates C S) : Acute C := by
  let _ := p.active
  refine hg.acute fun x hx y hy => ?_
  exact ge_of_tendsto' (p.gram ⟨x,hx⟩ ⟨y,hy⟩) (fun i => Replica.pairing_nonneg ..)

/-- The spectral mass bound does not require the first projection
of a magnetic dipole to be nonzero. -/
structure Data (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Δ d M : ℝ) where
  cone : ProperCone ℝ E
  family : Set E
  projected : Projection family
  generates : Generates cone family
  turns : Turns cone
  dipole : E
  fixed : ∀ i, turns.move i dipole = dipole
  atom : ‖dipole‖^2 ≤ M
  words : Words cone dipole
  axis : Axis turns family dipole Δ d

theorem Data.visible [Nontrivial E] (X : Data E Δ d M) : 0 < M :=
  (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (X.words.dipole_ne (X.projected.acute X.generates)))).trans_le X.atom

theorem Data.rank [FiniteDimensional ℝ E] (X : Data E Δ d M) (hd : 0 < d) :
    Module.finrank ℝ E ≤ 1 :=
  simple X.words X.axis X.generates (X.projected.acute X.generates) X.fixed hd

variable {P : Fiber} {Ω : P.E} {Q : FieldLaw 2} {μ : Spectrum}

theorem spectral (h : Bond.Detected Q Δ e) (r : Bond.Radial Q Δ μ) :
    ∀ᵐ x ∂μ .singlet, e ≤ x.1 := by
  obtain ⟨L,μ',⟨r'⟩,hd,⟨C,hC⟩,_⟩ := h
  apply r.above hd
  refine ⟨C,?_⟩
  filter_upwards [hC,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht ht' ht''
  rwa [r.singlet_eq r' ht' ht'']

def Ground (P : Fiber) (Ω : P.E) (Δ e : ℝ) (μ : Spectrum) : Prop :=
  ∀ d ≤ e, First P Ω d → Nonempty
    (Data (singlet P Ω d) Δ d ((μ .singlet).real {(d,0)}))

theorem Ground.rank (hg : Ground P Ω Δ e μ) (he : 0 < e)
    (h : Bond.Detected Q Δ e) (r : Bond.Radial Q Δ μ) :
    Module.finrank ℝ (singlet P Ω e) ≤ 1 := by
  by_cases h₀ : singlet P Ω e = ⊥
  · by_contra! hn
    exact Submodule.nontrivial_iff_ne_bot.mp
      (Module.nontrivial_of_finrank_pos (zero_lt_one.trans hn)) h₀
  obtain ⟨d,hd,hfirst⟩ := first h₀
  obtain ⟨X⟩ := hg _ hd hfirst
  have hde : d = e := by
    by_contra hn
    let _ : Nontrivial (singlet P Ω d) := Submodule.nontrivial_iff_ne_bot.mpr hfirst.1
    have hv := X.visible
    have hzero : μ .singlet {(d,0)} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp (spectral h r))
      intro a ha
      have ha' : a = (d,0) := Set.mem_singleton_iff.mp ha
      subst a
      exact (hd.lt_of_ne hn).not_ge
    rw [measureReal_def,hzero,ENNReal.toReal_zero] at hv
    exact lt_irrefl _ hv
  subst d
  exact X.rank he

/-- Replace the rank assumption in the one-plane thermal argument
by neutral replica tests and one charge-one channel. -/
theorem physical {ν : ProbabilityMeasure (SpinConfiguration 2)} {L : LatticeFamily}
    {f : RealTest} (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hL : IsRawField L)
    (h : ∀ (n : ℕ → ℕ) (hp : ∀ i, 0 < n i) (Q : FieldLaw 2) (Δ e : ℝ), StrictMono n →
      HasFieldLimit atTop (fun i => law ν L (probeUnit ν L f) (reciprocal (n i) (hp i))) Q →
      Bond.Detected Q Δ e →
      ∀ r X Y, Packet ν (e+1) n r X → Packet ν (e+1) n r Y →
      ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ (I : Image ν (n ∘ v) (X ∘ v) (Y ∘ v)) (μ : Spectrum),
        Nonempty (Bond.Radial Q Δ μ) ∧ Ground I.P I.vacuum Δ e μ ∧
        ∀ χ, I.P.bottom χ < 3 → Fourth.Sources (n ∘ v) (I.P.bottom χ)) :
    Fourth.Physical ν L f := by
  intro n hp Q Δ e hn hQ hd r X Y hx hy
  obtain ⟨v,hv,I,μ,⟨R⟩,hg,hc⟩ := h n hp Q Δ e hn hQ hd r X Y hx hy
  obtain ⟨hl,_,he,_⟩ := hd.interval hν hL hQ
  exact ⟨v,hv,I,hg.rank (by linarith only [hl,he]) hd R,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end
