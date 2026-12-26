module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Mean
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Channel

/-! The lattice posterior for the actual projection record, with or without a finite
auxiliary experiment. The record itself can vary with the configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Moderate.Record Information
open Moderate.Variance (Tame)
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)

abbrev Config (T : Type) (N : ℕ+) := Vertex T → Spin N
abbrev History (T : Type) (N : ℕ+) := Config T N → Finset (Vertex T)

variable {N : ℕ+} {a b : Fin N} {T κ : Type} [Fintype T] [DecidableEq T]
  {H : Config T N → ℝ} (hab : a ≠ b) (hH : Continuous H)
  {Q : History T N} {F : (T → Spin N) → ℝ}

def record (S : Finset (Vertex T)) (σ : Config T N) : Expectation (T → Spin N) where
  val F := look hab H (fun τ => F (lower τ)) S σ
  map_const c := look_const hab hH c σ
  map_add hF hG := look_add hab hH (hF.comp continuous_lower) (hG.comp continuous_lower) σ
  map_mul c {_} _ := look_const_mul hab c σ
  map_pos {F} hF hp := by
    rw [look_eq_tilted]
    let μ := (fresh (Vertex T) N).tilted fun q => H (graft hab S σ q.1 q.2)
    have : IsProbabilityMeasure μ :=
      isProbabilityMeasure_tilted (integrable_continuous (continuous_section hab hH S σ).rexp)
    exact (Expectation.prior μ).pos
      (continuous_section hab (hF.comp continuous_lower) S σ) fun _ => hp _
  map_le hF hG h := by
    rw [look_eq_tilted, look_eq_tilted]
    let μ := (fresh (Vertex T) N).tilted fun q => H (graft hab S σ q.1 q.2)
    have : IsProbabilityMeasure μ :=
      isProbabilityMeasure_tilted (integrable_continuous (continuous_section hab hH S σ).rexp)
    exact integral_mono
      (integrable_continuous (continuous_section hab (hF.comp continuous_lower) S σ))
      (integrable_continuous (continuous_section hab (hG.comp continuous_lower) S σ)) fun _ => h _

def posterior (Q : History T N) (σ : Config T N) : Expectation (T → Spin N) :=
  record hab hH (Q σ) σ

theorem record_continuous (hF : Continuous F) (S : Finset (Vertex T)) :
    Continuous fun σ => record hab hH S σ F := continuous_look hab hH (hF.comp continuous_lower)

theorem record_known (S : Finset (Vertex T)) (σ τ : Config T N)
    (he : ∀ i ∈ S, spinProj a b (σ i) = spinProj a b (τ i)) :
    record hab hH S τ = record hab hH S σ := by
  have ext (P Q : Expectation (T → Spin N)) (h : ∀ G, P G = Q G) : P = Q := by
    obtain ⟨p,_,_,_,_,_⟩ := P
    obtain ⟨q,_,_,_,_,_⟩ := Q
    have heq : p = q := funext h
    subst p
    rfl
  exact ext _ _ fun G => known_look (H := H) (F := fun x => G (lower x)) hab σ τ he

theorem posterior_observed (hQ : Adapted a b Q) (φ : Expectation (T → Spin N) → ℝ) :
    Observed a b Q (fun σ => φ (posterior hab hH Q σ)) := by
  intro σ τ he
  dsimp only [posterior]
  rw [hQ σ τ he, record_known hab hH _ σ τ he]

theorem posterior_tame (hq : Levels Q) (hF : Continuous F) :
    Tame fun σ => posterior hab hH Q σ F :=
  Variance.tame_look hab hH (hF.comp continuous_lower) hq

variable [Fintype κ] (D : Channel (T → Spin N) κ)

theorem mass_continuous (S : Finset (Vertex T)) (i : κ) :
    Continuous fun σ => D.mass (record hab hH S σ) i :=
  record_continuous hab hH (D.cont i) S

theorem lawAt_continuous (hF : Continuous F) (S : Finset (Vertex T)) (i : κ) :
    Continuous fun σ => D.lawAt (record hab hH S σ) i F :=
  (record_continuous (F := fun τ => D.prob i τ * F τ) hab hH ((D.cont i).mul hF) S).div
    (mass_continuous hab hH D S i) fun _ => (D.mass_pos _ _).ne'

theorem gain_continuous (hF : Continuous F) (S : Finset (Vertex T)) :
    Continuous fun σ => D.gain (record hab hH S σ) F :=
  continuous_finsetSum _ fun i _ =>
    (mass_continuous hab hH D S i).mul ((lawAt_continuous hab hH D hF S i).pow 2)

theorem entropy_continuous (S : Finset (Vertex T)) :
    Continuous fun σ => D.entropy (record hab hH S σ) :=
  continuous_finsetSum _ fun i _ =>
    (mass_continuous hab hH D S i).mul (((mass_continuous hab hH D S i).div_const (D.ref i)).log
      fun _ => (div_pos (D.mass_pos _ i) (D.ref_pos i)).ne')

theorem mass_tame (hq : Levels Q) (i : κ) : Tame fun σ => D.mass (posterior hab hH Q σ) i :=
  tame_levels hq (fun S => mass_continuous hab hH D S i)

theorem lawAt_tame (hq : Levels Q) (hF : Continuous F) (i : κ) :
    Tame fun σ => D.lawAt (posterior hab hH Q σ) i F :=
  tame_levels hq (fun S => lawAt_continuous hab hH D hF S i)

theorem gain_tame (hq : Levels Q) (hF : Continuous F) :
    Tame fun σ => D.gain (posterior hab hH Q σ) F :=
  tame_levels hq (gain_continuous hab hH D hF)

theorem entropy_tame (hq : Levels Q) : Tame fun σ => D.entropy (posterior hab hH Q σ) :=
  tame_levels hq (entropy_continuous hab hH D)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
