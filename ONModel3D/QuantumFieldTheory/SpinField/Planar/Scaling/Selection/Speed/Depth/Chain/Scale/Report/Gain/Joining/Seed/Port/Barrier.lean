module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior.Report

/-! Condition the actual microscopic reading on any short word
which discloses the active box. The same reading is used at all
locations and with all extensions of the report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)

variable {A U : Type} [Nonempty A] [Nonempty U] {m R L : ℕ} {v : Site}
    {Γ : Finset Site} {D : Layout m}


open UniqueCFT.Report (Law)
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ν : ProbabilityMeasure Ω} {ρ : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {q : Reference.Letters A} {κ δ : ℝ} {P : Sensor A 0 L}
    (hν : IsFreeBoundaryState betaChi ν) (r : Rows D A)
    (t : Balance.Track A ρ J b G) (p : Prices D A)
    (hp : Reported ν q P κ δ)
    {Y : Type} {d : Word (Word A m) R → Y} {u : Site} {n : ℕ}
    {ε : ℝ}
local notation "vol" => (r.volume t p hν)
local notation "e" => (Growth.Private.Volume.seed (vol) (Reading.readings (vol) hp (Extract.logWeight p)))

omit [Nonempty A] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem clean (a : Growth.Private.Volume ν A U m) (W : Site → Word A m → ℝ)
    (hn : 9 ≤ n) (x : Ω × a.State) :
    (a.seed (Reading.readings a hp W)).energy u n x =
      Reading.energy ν P W u (n/3) (a.input x.2) x.1 :=
  ite_eq_left hn

private theorem tape_report {B X : Type} [Fintype B] [Fintype X] [MeasurableSpace B]
    [MeasurableSingletonClass B] {μ : Measure (Ω × B)} [IsProbabilityMeasure μ]
    {w : Weight Γ B} {f : Ω × B → ℝ} {a : Draw Γ B → ℝ}
    {F : Draw Γ B → ℝ} {r : B → X} {d : X → Y} {p : X → ℝ}
    (hm : μ.map (Sample.tape Γ) = w.law)
    (hs : Shield.Frontier.Display μ (r ∘ Prod.snd) p)
    (hf : Measurable f) (hF : Measurable F) (he : f =ᵐ[μ] F ∘ Sample.tape Γ)
    (ha : Reads a F)
    (hc : Posterior.Priced w (.record (id ∘ r)) (.record (d ∘ r)) a ε) :
    Barrier μ (r ∘ Prod.snd) p d f ε := by
  have : StandardBorelSpace (Ω × B) :=
    @StandardBorelSpace.prod Ω _ B _ (inferInstanceAs (StandardBorelSpace Ω))
      (inferInstanceAs (StandardBorelSpace B))
  exact Posterior.report (μ := μ) (w := w) (r := r) (b := d) (F := F)
    (a := a) (s := Sample.tape Γ) (Sample.measurable_tape _) hm hs hf hF he ha hc

set_option maxHeartbeats 1500000 in
include hp in
omit [Nonempty U] in
theorem record_price {μ : Measure (Ω × D.State A U)} [IsProbabilityMeasure μ]
    {w : Weight D.region (D.State A U)} {f : Ω × D.State A U → ℝ}
    {p₀ : Word (Word A m) R → ℝ} {W : Site → Word A m → ℝ}
    (hn : 6*(m+9) ≤ n)
    (hd : ∀ x y : D.State A U, d (Seed.read D.input v R x) = d (Seed.read D.input v R y) →
      Seed.read D.input u n x = Seed.read D.input u n y)
    (hc : Control D w L n (width m • u) ε)
    (hm : μ.map (Sample.tape D.region) = w.law)
    (hs : Shield.Frontier.Display μ (Seed.read D.input v R ∘ Prod.snd) p₀)
    (hf : Measurable f)
    (hr : ∀ x, f x = Reading.energy ν P W u (n/3) (D.input x.2) x.1) :
    Barrier μ (Seed.read D.input v R ∘ Prod.snd) p₀ d f ε := by
  let F := fun x : Draw D.region (D.State A U) => f (restore D x)
  have hF : Measurable F := hf.comp
    (((continuous_fillRegion D.region).measurable.comp
      (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  have he : f =ᵐ[μ] F ∘ Sample.tape D.region := by
    obtain ⟨_,_,g,_⟩ := hc
    refine .of_forall fun x => ?_
    rw [Function.comp_apply]
    unfold F
    rw [hr x,hr (restore D (Sample.tape D.region x))]
    exact restore_energy (W := W) (v := u) g hp hn x
  have hms : MeasurableSingletonClass (D.State A U) :=
    inferInstanceAs (MeasurableSingletonClass ((i : D.Index) → D.letter A U i))
  refine tape_report (B := D.State A U) (μ := μ) (w := w) (r := Seed.read D.input v R)
    (d := d) (F := F)
    (a := fun x => Reading.energy ν P W u (n/3) (D.input x.2) (restore D x).1)
    hm hs hf hF he ?_ ?_
  · intro x y hx
    rw [show F x = _ from hr (restore D x),show F y = _ from hr (restore D y)]
    exact hx
  exact read_price (W := W) (f := Seed.read D.input v R) (b := d) (v := u) hp hn hd hc

set_option maxHeartbeats 1200000 in
theorem barrier (hn : 6*(m+9) ≤ n)
    (hd : ∀ x y : D.State A U, d (Seed.read D.input v R x) = d (Seed.read D.input v R y) →
      Seed.read D.input u n x = Seed.read D.input u n y)
    (hc : Control D (vol).weight L n (width m • u) ε) :
    Barrier (e).μ.toMeasure (Seed.read (e).report v R) ((e).law v R) d ((e).energy u n) ε := by
  obtain ⟨_,hf⟩ := (e).bounded u n
  have hprob : IsProbabilityMeasure (show Measure (Ω × D.State A U) from (vol).paid) := (e).μ.prop
  exact record_price (μ := (vol).paid) (w := (vol).weight) (W := Extract.logWeight p)
    (f := (e).energy u n) (p₀ := (e).law v R) hp hn hd hc
    (vol).paid_map ((e).shown v R) hf.1 (clean hp (vol) _ (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
