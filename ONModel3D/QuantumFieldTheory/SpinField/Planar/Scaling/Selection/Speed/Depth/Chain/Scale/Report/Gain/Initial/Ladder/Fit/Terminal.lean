module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Layout

/-! A direct terminal comparison for a prescribed gain.
The two marks and the harmonic approximation share the available
margin with the eventual calibration error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory Filter NonGaussian Critical StatisticalMechanics
open Recovery.Letter
open Piece (Row Heights)
open Quantize (Plan)
open Restart.Symmetry (shifted)
open Recovery.Layer.Match.Draw (variation variation_triangle reference)
open Recovery.Layer.Match.Stair (Region)
open Recovery.Layer.Band (domain)
open Ladder.Cross (Layout Ready)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {q r l : ℕ} {ν : ProbabilityMeasure Ω} {m b ε δ a d : ℝ}
    {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {P : Plan H (volume : Measure (Heights q))} {c : Site}
    {f : Row q r → RealTest} {R : Piece.Vector q r → Law (P.Alphabet (Row q r × Fin 2))}
    {e : Tag.Gain} {X : Layout ν δ q r m}

def Guard (ε d : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Site} {L n : ℕ} {V : Finset Site} {P Q : Sensor A c L},
    P.Close Q V d → Q.Small n V (ε/2) → P.Small n V ε

theorem guard (hε : 0 < ε) : ∃ d > (0:ℝ), Guard ε d := Sensor.stable hε

theorem response (h : Sample ν P m b f R l) (hR : ∀ a, Continuous fun x => (R x).mass a)
    {t : ℝ} {U : Sensor (P.Alphabet (Row q r × Fin 2) × Tag.Bits) c l}
    (hu : ∀ σ i, ∃ u, U.read σ i = e.response (R 0) (R (Bump.raw ν c l f i σ)) t u)
    {μ : ProbabilityMeasure Ω} {i : Site} (hi : Region μ c l i) :
    let Y := Draw.grid P ν c l r m
    (∫ σ, U.distance (Y.pair (Sensor.noise (e.law 0 0) c l)) i σ ∂μ.toMeasure) ≤ 4*e.val + b := by
  intro Y
  let Z := Bump.reader ν c l f R hR
  let t₀ := e.law 0 0
  have hv := (Z.distance_test Y i).integrable μ.toMeasure
  refine (integral_mono ((U.distance_test _ i).integrable μ.toMeasure)
    ((integrable_const (4*e.val)).add hv) (fun σ => ?_)).trans ?_
  · obtain ⟨u,he⟩ := hu σ i
    change variation (U.read σ i) ((Y.read σ i).pair t₀) ≤ 4*e.val + Z.distance Y i σ
    rw [he]
    refine (variation_triangle _ ((Z.read σ i).pair t₀) _).trans
      (add_le_add (e.response_near _ _ t u) ((Tag.distance_pair _ _ _ _).trans ?_))
    simp only [sub_self,abs_zero,Finset.sum_const_zero,add_zero]
    exact le_rfl
  rw [integral_add' (integrable_const _) hv,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl (h hi)

theorem grid_small (h : Ready X P) (hl : X.D.test.N ≤ l) :
    Everywhere (Draw.grid P ν c l r m) (X.middle.need/2) := by
  let Y := Draw.grid P ν c l r m
  let u := (P.partition (Row q r × Fin 2)).law (F := 0) measurable_const
  have he : Same Y (Y.pair (masked Y u ∅)) := by
    intro i
    simp only [Sensor.pair,masked_out Y u (Set.notMem_empty i)]
    exact Matching.noise _ u
  exact he.symm.everywhere (h.grid.first hl (h.grid.projects _ _) ∅ u)

theorem terminal (h : Ready X P) (hδ : δ ≤ ε) (hg : Guard ε d)
    (ha : a + (4*e.val+b) ≤ d) (hs : Samples ν P m b f R)
    (hR : ∀ a, Continuous fun x => (R x).mass a) :
    ∀ᶠ l : ℕ in atTop, ∀ (c : Site) (n : ℕ), 4 ≤ n →
      ∀ (T Q : Sensor (P.Alphabet (Row q r × Fin 2) × Tag.Bits) c l) (t : ℝ),
        (∀ σ i, ∃ u, T.read σ i = e.response (R 0) (R (Bump.raw ν c l f i σ)) t u) →
        Q.Close T (domain n) a → Q.Small n (domain n) ε := by
  filter_upwards [hs.sampled,eventually_ge_atTop X.D.test.N] with l hu hl c n hn T Q t ht hq
  let Y := Draw.grid P ν c l r m
  have hv : T.Close (Y.pair (Sensor.noise (e.law 0 0) c l)) (domain n) (4*e.val+b) :=
    fun _ _ _ hi => response hu hR ht (reference c l hi)
  refine hg (fun v hv' i hi => (hq.triangle hv v hv' i hi).trans ha) ?_
  exact (((grid_small h hl).mono (X.top_le.trans (div_le_div_of_nonneg_right hδ zero_le_two)))
    n hn).noise _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
