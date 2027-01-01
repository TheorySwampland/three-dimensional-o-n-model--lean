module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Finite

/-! On the entire prescribed time window the one-step determinants are uniformly smaller than any fixed exponential. -/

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

def Controlled (K : Channel (width m) A) (l : Filter ℕ) (j : ℕ → ℕ)
    (z : ℕ → ℤ → Letters A) (U : ℤ → Reference.Expansion ℕ A X) :=
  ∀ k p M B : ℕ, 1 ≤ B → 1 ≤ p → ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ B*j s →
    Local K (z s i) U k p M B s (j s) i

set_option maxHeartbeats 1200000 in
theorem uniform (hg : Guard ν ε C c) (hC : 0 < C) (hc' : 0 < c)
    (hv : Guarded ν ε hc l T z) (hq : ∀ s i, Homogeneous (z s i))
    (hu : ∀ s i S, Reads (entries (z s i) S) U s i)
    (hp : ∀ s i S y, 0 < entries (z s i) S y)
    (hr : Latent.Consistent U) (hj : Tendsto j l atTop) (ht : Long l j T)
    (hw : Actual.Integrability.Whole l (Probe.scale j) T z U)
    (ha : Ancestor l (Probe.scale j) T z U) :
    Controlled K l j z U := by
  rintro k (_|p) M B hB h₀
  · omega
  obtain ⟨R₀,_,h₁⟩ := wide hj ht hw hp hu k 4 B
  obtain ⟨S₀,_,h₂⟩ := wide hj ht hw hp hu k ((2*p+1)*2) B
  obtain ⟨C₀,_,h₃⟩ := starts ha ht k B m
  obtain ⟨d₀,n,h₄⟩ := Collar.select B m k p M C₀ R₀ S₀
  filter_upwards [ht B,h₁,h₂,h₃ n,hj.eventually h₄,
    hj.eventually (funded hc hg hC hc' k B d₀),hv B,hj.eventually_ge_atTop 1]
    with s hjs hs ht' hu' h₅ h₆ h₇ hj' i hi
  have h₈ : T s ≤ B*T s := Nat.le_mul_of_pos_left _ hB
  exact finite hc hr (hq s i) (hu s i) (hp s i) (hs i hi) (ht' i hi) h₅ (hu' i hi)
    hj' hB (h₆ (h₇ i (by omega) 0 (by omega)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
