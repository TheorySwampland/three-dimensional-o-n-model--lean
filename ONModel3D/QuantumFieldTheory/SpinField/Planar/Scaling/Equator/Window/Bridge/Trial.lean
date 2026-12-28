module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Critical

/-! For arbitrary plan randomness the averaged bridge contribution
fits the recursive ramp budget. A single polynomial degree suffices
for all radii, panels and rectangular pin sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum betaChi)
open Ramp (Panel Rate Ready)
open Ramp.White (Tag labels)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open UniqueCFT.Entropy (cmi)

variable {C D ν K : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}

theorem ready (d : Rate) {c : Site} {r : ℕ} {J : Finset Site} (g : Ramp.Gap c r J)
    {N : ℝ} (h₈ : 8 ≤ N) (h : Ready d r g.width N) :
    1 ≤ r ∧ 8*N ≤ r ∧ 1 / g.width ≤ N ∧ N^d.p ≤ N^(96*d.p) ∧ 1/N ≤ d.C / N^d.α := by
  have hN : 1 ≤ N := by linarith only [h₈]
  have hr : 8*N ≤ r := by
    calc
      _ ≤ N*N := mul_le_mul_of_nonneg_right h₈ (by positivity)
      _ = N^2 := (sq N).symm
      _ ≤ N^d.p := pow_le_pow_right₀ hN d.degree
      _ ≤ _ := h.radius
  have hr' : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith only [hr,hN])
  have hw : 1 / g.width ≤ N := by
    have he : 1 ≤ 1 / g.width :=
      (one_le_div g.width_pos).mpr (by unfold Ramp.Gap.width; linarith only [g.one,g.two])
    exact (le_self_pow₀ he (show d.p ≠ 0 by have := d.degree; omega)).trans h.width
  have hm : N^d.p ≤ N^(96*d.p) := pow_le_pow_right₀ hN (by omega)
  have hden : N^d.α ≤ N := Real.rpow_le_self_of_one_le hN d.small
  exact ⟨hr',hr,hw,hm,div_le_div₀ (zero_le_one.trans d.constant) d.constant (by positivity) hden⟩

theorem trial (a : Calibration μ D C ν) (d : Rate) (q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {r : ℕ} {J U : Finset Site} (g : Ramp.Gap c r J),
      Ready d r g.width N → ∀ {L R : Panel}, L.Fits g.left.band (N^(96*d.p)) →
      R.Fits g.right.band (N^(96*d.p)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω) (Y : Ω → Panel)
        (A : Ω → Finset Site), U ⊆ g.middle → (∀ t, (Y t).Fits U (N^d.p)) →
      Plan μ ρ L.support R.support (fun t => J ∪ A t) (N^q) (K / N^(exponent d.p q)) →
      Integrable (fun t => g.cross (Ramp.White.table a.free (boxSum μ r)) L R (Y t) (A t))
        ρ.toMeasure →
      (∫ t, g.cross (Ramp.White.table a.free (boxSum μ r)) L R (Y t) (A t) ∂ρ.toMeasure) ≤
        d.C / N^d.α := by
  filter_upwards [powers a d.p q hk,eventually_ge_atTop (8:ℝ)] with N hn h₈
  obtain ⟨m,H,hh,s,hloss⟩ := hn
  intro c r J U g h L R hl hu Ω inst ρ Y A hi hv w hf
  have hN := s.large
  obtain ⟨hr',hr,hw,hm,hden⟩ := ready d g h₈ h
  have hv' (t) : (Y t).Fits U (N^(96*d.p)) :=
    ⟨(hv t).1, fun i hi => ⟨((hv t).2 i hi).1,((hv t).2 i hi).2.trans hm⟩⟩
  have hb := sampled C D (N^(96*d.p)) m hr' hh (by positivity : 0 ≤ K / N^(exponent d.p q))
    (hl.1.trans (band_cover g.left)) (hu.1.trans (band_cover g.right)) w hf
    (fun t => pointwise a s g hw hr hl hu (hv' t) hi (A t) hh (w.cover t))
  exact (hb.trans hloss).trans hden

theorem trial_mean (a : Calibration μ D C ν) (d : Rate) (q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {r : ℕ} {J U : Finset Site} (g : Ramp.Gap c r J),
      Ready d r g.width N → ∀ {L R : Panel}, L.Fits g.left.band (N^(96*d.p)) →
      R.Fits g.right.band (N^(96*d.p)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω) (Y : Ω → Panel)
        (A : Ω → Finset Site), U ⊆ g.middle → (∀ t, (Y t).Fits U (N^d.p)) →
      (∀ t, A t ⊆ U) →
      (∀ t, ∃ B : Finset (Site × Site), J ∪ A t = B.biUnion rect ∧ (B.card : ℝ) ≤ N^q) →
      (∃ᶠ Λ in atTop, Mean μ ρ g.left.band g.right.band (fun t => J ∪ A t) Λ r
        (K / N^(exponent d.p q))) →
      Integrable (fun t => g.cross (Ramp.White.table a.free (boxSum μ r)) L R (Y t) (A t))
        ρ.toMeasure →
      (∫ t, g.cross (Ramp.White.table a.free (boxSum μ r)) L R (Y t) (A t) ∂ρ.toMeasure) ≤
        d.C / N^d.α := by
  filter_upwards [powers a d.p q hk,eventually_ge_atTop (8:ℝ)] with N hn h₈
  obtain ⟨m,H,hh,s,hloss⟩ := hn
  intro c r J U g h L R hl hu Ω inst ρ Y A hi hv ha ho w hf
  have hN := s.large
  obtain ⟨_,hr,hw,hm,hden⟩ := ready d g h₈ h
  have hv' (t) : (Y t).Fits U (N^(96*d.p)) :=
    ⟨(hv t).1, fun i hi => ⟨((hv t).2 i hi).1,((hv t).2 i hi).2.trans hm⟩⟩
  have hb := whole_mean a s g hw hr (fun _ => L) (fun _ => R) Y A
    (fun _ => hl) (fun _ => hu) hv' hi ha hh ho (by positivity) w hf
  exact (hb.trans hloss).trans hden

/-- A prescribed inverse power for the two-panel information on
a finite free graph. All reported prices are in the given common
unit X, which can differ from the side-band susceptibility. -/
theorem finite_decay (a : Calibration μ D C ν) (p q k : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {r : ℕ} {J Λ : Finset Site} (g : Ramp.Gap c r J),
      1 / g.width ≤ N → 8*N ≤ r → ∀ (σ : SpinConfiguration 2) {X T : ℝ},
      0 < X → T / X ≤ N^(96*p) / boxSum μ r →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω) (L R : Ω → Panel)
        (Y : Ω → Finset Tag) (A : Ω → Finset Site),
      (∀ t, (L t).Fits g.left.band T) → (∀ t, (R t).Fits g.right.band T) →
      (∀ t, Limited (Y t) T) →
      (∀ t, Disjoint (Y t) (tags (L t))) → (∀ t, Disjoint (Y t) (tags (R t))) →
      (∀ t, A t ⊆ Λ) → (∀ t, ∀ j ∈ Y t, j.1 ∈ Λ) → move c (box (4*r)) ⊆ Λ →
      (∀ t, ∃ B : Finset (Site × Site), A t = B.biUnion rect ∧ (B.card : ℝ) ≤ N^q) →
      Mean μ ρ g.left.band g.right.band A Λ r (K / N^(exponent p (q+k))) →
      Integrable (fun t => cmi (Ramp.White.H (volumeLaw betaChi Λ 0 σ) X)
        (L t).read (labels (A t) (Y t)) (R t).read) ρ.toMeasure →
      (∫ t, cmi (Ramp.White.H (volumeLaw betaChi Λ 0 σ) X)
        (L t).read (labels (A t) (Y t)) (R t).read ∂ρ.toMeasure) ≤ 1 / N^k := by
  filter_upwards [powers_order a p q k hk] with N hN
  obtain ⟨m,H,hh,s,he⟩ := hN
  intro c r J Λ g hw hr σ X T hx hp Ω inst ρ L R Y A hl hu hv h₁ h₂ hs hd ht ho w hi
  have hn := s.large
  exact (finite_mean a s g hw hr σ hx hp L R Y A hl hu hv h₁ h₂ hs hd ht hh ho
    (by positivity) w hi).trans he

theorem calibration (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist)
    {η c B : ℝ} (hη : 0 < η) (hc : 0 < c) (hg : Thermal.Reheat.Growth η c B) :
    ∃ D C ν, Calibration μ D C ν := by
  obtain ⟨D,C,ν,hD,hp,ha⟩ :=
    Window.Prediction.exists_profile hμ (Window.Prediction.one_arm hμ ht) hη hc hg
  exact ⟨D,C,ν,hμ,hD,hp,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
