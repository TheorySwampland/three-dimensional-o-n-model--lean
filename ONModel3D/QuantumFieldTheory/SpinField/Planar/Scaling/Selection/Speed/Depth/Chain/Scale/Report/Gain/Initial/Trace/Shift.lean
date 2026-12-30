module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Energy

/-! A repeated physical sensor has translation-invariant word laws. Any finite window can therefore be read inside a box centered at its next site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset StatisticalMechanics Filter MeasureTheory Reference
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open Carrier.Tier (duo)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A B : Type} {L N n : ℕ} {i j : Site} {S : Finset Site}

def Inside (S : Finset Site) (i : Site) (N : ℕ) := ∀ j ∈ S, -i+j ∈ box N

theorem inside_box (S : Finset Site) (i : Site) (n : ℕ) :
    ∃ N, box n ⊆ box N ∧ Inside S i N := by
  obtain ⟨N,hn,hb⟩ := ((eventually_subset_box (box n)).and
    (eventually_subset_box (S.image fun j => -i+j))).exists
  exact ⟨N,hn,fun _ hj => hb (mem_image_of_mem _ hj)⟩

theorem window_iff : j ∈ window n i ↔ -i+j ∈ box n := by
  simpa only [add_neg_cancel_left,window] using
    (mem_move (Λ := box n) i (-i+j))

def crop (h : Inside S i N) (x : Word A N) : Pattern A S :=
  fun j => x ⟨-i+j.val,h _ j.property⟩

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem moved_sum (hp : Homogeneous p) (h : Inside S i N) (F : Pattern A S → ℝ) :
    (∑ x : Word A N, entries p (box N) x * F (crop h x)) =
      ∑ y : Pattern A S, entries p S y * F y := by
  have hs : p.toMeasure.map (Reference.shift (-i)) = p.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (hp (-i))
  have hm : Measurable fun y : Site → A => F (S.restrict y) :=
    (measurable_of_finite F).comp (Finset.measurable_restrict _)
  refine (Meet.Bulk.cylinder p (fun x => F (crop h x))).symm.trans ?_
  change (∫ x, F (S.restrict (Reference.shift (-i) x)) ∂p.toMeasure) = _
  rw [← integral_map (Reference.measurable_shift (-i)).aemeasurable hm.aestronglyMeasurable,hs]
  exact Meet.Bulk.cylinder p F

theorem stationary {P : Sensor A 0 L} (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (h : Repeated L P.read) : Homogeneous (signalLaw ν P) := by
  let τ (i : Site) := StatisticalMechanics.shift (N := 2) (center 0 L i)
  refine (Carrier.reader P).homogeneous ν τ
    (fun i => (NonGaussian.Threshold.state_of_free hν).stationary (center 0 L i)) ?_
  intro i σ j
  change P.read σ (i+j) = P.read (τ i σ) j
  rw [h σ (i+j),h (τ i σ) j]
  unfold τ
  rw [Stiffness.Stem.shift_shift]
  simp only [center,zero_add,smul_add]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem duo_repeated [Fintype B] {P : Sensor A 0 L} (h : Repeated L P.read)
    (K : A → Law B) : Repeated L (duo P K).read := by
  intro σ i
  ext z
  change (P.read σ i).mass z.1 * (K z.1).mass z.2 =
    (P.read (StatisticalMechanics.shift (center 0 L i) σ) 0).mass z.1 * (K z.1).mass z.2
  rw [h σ i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
