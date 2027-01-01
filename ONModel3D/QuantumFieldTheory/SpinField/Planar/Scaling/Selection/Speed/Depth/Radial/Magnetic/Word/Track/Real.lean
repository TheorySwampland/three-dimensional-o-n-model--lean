module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Uniform

/-! At zero degree every occupied window admits the same uniform conditional exchange estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track

open Critical Reference Finset WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Layer.Band.Tree (combine power extract)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Meet.Separation (transition)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (Gate Joint crop add triple stage outcome)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h N D : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {a : Cell}
    (hc : Meet.Mixing.Interior K) (hs : K.support (a.rim h) ⊆ S)

open Magnetic.Word.Collar (Guard Guards Guarded charge)
open NonGaussian MeasureTheory Real Filter
open Magnetic.Word.Random (Paid)
open scoped Topology

variable [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A] {q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε C c : ℝ} {k B d M : ℕ}
local notation "R" => Meet.Terminal.rule hc

open Magnetic.Word.Collar (radius Bill)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Survey (sparseCost Ancestor)
open PowerSeries
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s d₀ n p : ℕ} {i : ℤ} {x : X}
    {l : Filter ℕ} {j T : ℕ → ℕ} {z : ℕ → ℤ → Letters A}
    {C₀ R₀ S₀ : ℝ}

def Screened (K : Channel (width m) A) (l : Filter ℕ) (j : ℕ → ℕ)
    (z : ℕ → ℤ → Letters A) :=
  ∀ M B : ℕ, 1 ≤ B → ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ B*j s →
    RealStep K (z s i) M B (j s)

set_option maxHeartbeats 950000 in
theorem real (hg : Guard ν ε C c) (hC : 0 < C) (hc' : 0 < c)
    (hv : Guarded ν ε hc l T z) (hq : ∀ s i, Homogeneous (z s i))
    (hj : Tendsto j l atTop) (ht : Long l j T) :
    Screened K l j z := by
  intro M B hB
  filter_upwards [ht B,hj.eventually (funded hc hg hC hc' 0 B M),hv B,
    hj.eventually_ge_atTop 1] with s hjs h₆ h₇ hj' i hi a h S hr hs I J _ _ F G hfg
  have h₈ : T s ≤ B*T s := Nat.le_mul_of_pos_left _ hB
  have he := h₆ (h₇ i (by omega) 0 (by omega)) a h hr.1 hr.2.1
  obtain ⟨N,hN,P,hP⟩ := Collar.placed m (show 0+1 ≤ B*j s from Nat.mul_pos hB hj')
    hr.2.1 hr.2.2.1
  have hS := hr.2.2.2.trans (Critical.Cut.box_subset (Collar.inside B m (j s)))
  exact measure hc hs hS P hN F G (hq s i) hP hfg (he.2 hN).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
