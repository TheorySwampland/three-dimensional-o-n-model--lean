module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Selected

/-! The annular determinant estimate now holds uniformly on every recorded layer up to the common depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


open MeasureTheory NonGaussian StatisticalMechanics WordJet
open Recovery.Layer.Band.Tree (power word pair word_measurable)
open Meet.Separation (remote measurable_remote)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Magnetic.Word.Random (Paid)
open Magnetic.Word.Cross (extended_mix later)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A]
    {K : Reference.Channel (width m) A} {q : Letters A}
    (hi : Meet.Mixing.Interior K)


open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (shell)
open Magnetic.Word.Probe (Reads)
open Meet.Erase (inputs)
open Magnetic.Word.Survey (ring)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {l : Filter ℕ} {T : ℕ → ℕ} {z : ℕ → ℤ → Letters A}
    {I J : Type} [Fintype I] [Fintype J]
    {S : Finset Site} (a : inputs K (ring u H) t ⊆ S)
    {F : (↥S → A) → I → ℝ} {G : (↥S → A) → J → ℝ}

open Magnetic.Word.Survey (LocalDensity Projects Ancestor sparseCost)
open Magnetic.Word.Latent (Consistent)
open Magnetic.Word.Screen (order)
variable {C₀ S₀ R₀ : ℝ} {M p h : ℕ}

set_option maxHeartbeats 1100000 in
theorem result (hg : Guard ν ε C c) (hC : 0 < C) (hc : 0 < c)
    (hv : Guarded ν ε hi l T z) (hq : ∀ s i, Homogeneous (z s i))
    (hu : ∀ s i S, Reads (entries (z s i) S) U s i)
    (hp : ∀ s i S y, 0 < entries (z s i) S y)
    (hr : Consistent U) (hb : Survey.Broad l T U)
    (ha : ∀ L ≤ l, ∀ a : ℕ → ℝ, Meet.PositiveScale L a →
      Meet.window a =O[L] (fun s => (T s:ℝ)) → Ancestor L a T z U) :
    Survey.Separation l T K U := by
  rintro k (_|p) M B h₀
  · omega
  let P := fun (_ : ℕ) s j => Claim K U k (p+1) M B s j
  have hh : Probe.Varies l T P := by
    intro L hl J₀ hj ht
    obtain ⟨R₀,_,h₁⟩ := costs hb hl hj ht k 4 B
    obtain ⟨S₀,_,h₂⟩ := costs hb hl hj ht k ((2*p+1)*2) B
    obtain ⟨C₀,_,h₃⟩ :=
      starts (ha L hl _ (Probe.positive hj) (Probe.short hj ht)) hj ht k B m
    obtain ⟨h,n,h₄⟩ := select B m k p M C₀ R₀ S₀
    refine ⟨0,?_⟩
    filter_upwards [ht,h₁,h₂,h₃ n,hj.eventually h₄,
      hj.eventually (strips hi hg hC hc k h B),(ready hi hv B).filter_mono hl]
      with s hjs hs ht' hu' h₅ h₆ h₇
    refine claim hi hr (hq s _) (hu s _) (hp s _) hs ht' h₅ hu' ?_
    intro t H N hH ht hH' hN b
    have he := h₆ (h₇ _ hjs _ ht) hH hH' hN b
    exact ⟨he.1,he.2.2⟩
  exact Probe.uniform (P := P) (fun _ _ _ _ _ => le_rfl) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
