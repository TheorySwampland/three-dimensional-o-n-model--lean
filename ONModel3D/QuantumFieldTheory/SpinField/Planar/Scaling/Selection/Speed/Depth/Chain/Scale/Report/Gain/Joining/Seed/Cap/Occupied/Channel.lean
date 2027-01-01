module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Uncut

/-! Recover a probability vector on the exterior record, simultaneously
for every private letter. Unused records default to the zero-field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory StatisticalMechanics Critical Filter
open Planar.Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Joining.Experiment.Reading (shrink)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (install Outer margin)
open Meet.Restart (Tight)
open Planar.Recovery.Smooth.Exterior (information)
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)

variable {A : Type} [Fintype A] {m n R N r : ℕ} {v : Site} {Δ τ : ℝ}
    {Y : Reader (Word A m)} {μ : FieldLaw 2} {Z : Finset Site}


private def regular (p : A → ℝ) := (∀ a, 0 < p a) ∧ ∑ a, p a = 1

private theorem regular_measurable {X : Type} [MeasurableSpace X] {f : X → A → ℝ}
    (h : ∀ a, Measurable fun x => f x a) : MeasurableSet {x | regular (f x)} := by
  simp only [regular,Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun a => measurableSet_lt measurable_const (h a)).inter
    (measurableSet_eq_fun (measurable_fun_sum _ fun a _ => h a) measurable_const)

private def fill (q : Law A) (p : A → ℝ) : Law A :=
  if h : regular p then ⟨p,h.1,h.2⟩ else q

private theorem fill_eq (q p : Law A) : fill q p.mass = p := by
  have h : regular p.mass := by
    refine ⟨p.positive,?_⟩
    simpa only [Law.mean,mul_one] using p.mean_const 1
  rw [fill,dite_eq_left h]

private theorem fill_measurable {X : Type} [MeasurableSpace X] (q : Law A) {f : X → A → ℝ}
    (h : ∀ a, Measurable fun x => f x a) (a : A) :
    Measurable fun x => (fill q (f x)).mass a := by
  have he (x) : (fill q (f x)).mass a = if regular (f x) then f x a else q.mass a := by
    unfold fill
    split <;> simp [*]
  simp_rw [he]
  exact Measurable.ite (regular_measurable h) (h a) measurable_const

theorem channel (Δ : ℝ) (h : Tight Y) (d : Outer μ Y n N Z)
    (hm : 2*(width R:ℝ) + ‖v‖ ≤ margin n) (hr : 2*width R+1 ≤ r)
    (hv : ∀ i ∈ box r, v+i ∈ Z ∪ box N) :
    ∃ U : Sensor (Probe → ℝ) (Word A m), ∀ i ∈ Z \ StatisticalMechanics.move v (box r),
      ∀ ω, U.read (Reflection.read (reflectedAt Δ) (center Δ m R v ω)) i =
        (install d).read (shrink Δ m ω) i := by
  let q := fun i => (install d).read 0 i
  have hh (i : Site) : ∃ u : (Probe → ℝ) → Law (Word A m),
      (∀ a, Measurable fun y => (u y).mass a) ∧
      ∀ _ : i ∈ Z \ StatisticalMechanics.move v (box r), ∀ ω,
        u (Reflection.read (reflectedAt Δ) (center Δ m R v ω)) =
          (install d).read (shrink Δ m ω) i := by
    by_cases hi : i ∈ Z \ StatisticalMechanics.move v (box r)
    · obtain ⟨hz,hn⟩ := mem_sdiff.mp hi
      have ho : (⟨i,hz⟩ : ↥Z) ∉ removed Z v r := fun ha => hn (mem_filter.mp ha).2
      choose f hf he using fun a => Planar.Recovery.Smooth.Exterior.Ball.factor
        (Inversion.remains h d hm hr hv _ (entry_outside hv ho) a)
      let g := fun y a => f a (Inversion.decode Δ m R v y)
      refine ⟨fun y => fill (q i) (g y),fill_measurable _
        (fun a => (hf a).comp (Inversion.measurable_decode ..)),?_⟩
      intro _ ω
      have he' : g (Reflection.read (reflectedAt Δ) (center Δ m R v ω)) =
          ((install d).read (shrink Δ m ω) i).mass := by
        funext a
        unfold g
        rw [Inversion.decode_center]
        exact (congrFun (he a) (shrink Δ m ω)).symm
      dsimp only
      rw [he',fill_eq]
    exact ⟨fun _ => q i,fun _ => measurable_const,fun he => (hi he).elim⟩
  choose u hu he using hh
  exact ⟨⟨fun y i => u i y,hu⟩,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
