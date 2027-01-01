module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Finite

/-! Transfer the selected prices to all translated annuli at the specified depth. -/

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
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℕ} {x : X}
    {l : Filter ℕ} {T : ℕ → ℕ} {z : ℕ → ℤ → Letters A}
    {I J : Type} [Fintype I] [Fintype J]
    {S : Finset Site} (a : inputs K (ring u H) t ⊆ S)
    {F : (↥S → A) → I → ℝ} {G : (↥S → A) → J → ℝ}

open Magnetic.Word.Survey (LocalDensity Projects Ancestor sparseCost)
open Magnetic.Word.Latent (Consistent)
open Magnetic.Word.Screen (order)
variable {C₀ S₀ R₀ : ℝ} {M p h : ℕ}

set_option maxHeartbeats 1600000 in
theorem claim (hc : Consistent U) (hq : Homogeneous q)
    (hu : ∀ S, Reads (entries q S) U s (-(j:ℤ))) (hp : ∀ S y, 0 < entries q S y)
    (h₁ : Costs U s j k 4 B R₀) (h₂ : Costs U s j k ((2*p+1)*2) B S₀)
    (hb : Bill B m j k p M h n C₀ R₀ S₀) (ha : Starts q U B m s j k n C₀)
    (hd : ∀ (t H N : ℕ), j^3 ≤ H → t+1 ≤ B*j → (H:ℝ) ≤ exp (B*(j:ℝ)) →
      ∀ (hH : H ≤ N) (b : Law A),
      2 * small j ≤ gap k H * width (extent m t) ∧
      ∀ i : Fin (k+1), Paid (Ring.hide b (H/2) (power (Meet.Terminal.rule hi) t)) q hH
        (Cross.low H i) (Cross.high_le H i) (base j ^ h)) :
    Claim K U k (p+1) M B s j := by
  intro x hx t H u hj ht hH hu' S hS a I J _ _ F G hfg
  obtain ⟨N,hN,P,hP⟩ := placed m ht hH hu'
  let b := K.rule (fun _ => Classical.arbitrary A)
  let f : Kernel (↥S → A) I := ⟨F,hfg.left.1,hfg.left.2⟩
  let g : Kernel (↥S → A) J := ⟨G,hfg.right.1,hfg.right.2⟩
  obtain ⟨he,hg⟩ := hd t H N hj ht hH hN b
  obtain ⟨W,T,hW,hT⟩ := ha x hx
  obtain ⟨d,β,hβ,v,hv,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hm,hn,hf,hr⟩ := hb.pay
  have hs := hS.trans (Critical.Cut.box_subset (inside B m j))
  rw [← base_pow]
  exact Latent.price_bound hi a hs P hN b f g hq hP hfg hg hc (hu S) (hp S)
    (fun E => h₁ x hx S hS E) hW hT hv hr he hn hf (base_pos _) h₃ hβ h₄ h₅ h₆ h₇ h₈ h₉
    (fun E => (h₂ x hx S hS E).trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
