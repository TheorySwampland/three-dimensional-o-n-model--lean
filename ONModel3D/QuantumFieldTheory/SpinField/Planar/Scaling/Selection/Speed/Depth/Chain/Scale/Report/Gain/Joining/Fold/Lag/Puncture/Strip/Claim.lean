module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Paid

/-! Use the same aperture, ancillary randomness and cylinder for every moving strip. Only second powers of the determinant are needed for terminal replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip

open Critical Reference Finset Filter Real
open MeasureTheory NonGaussian WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent power)
open Meet.Erase (inputs)
open Magnetic.Word.Random (Kernel Paid)
open Magnetic.Word.Survey (ring Ancestor)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Latent (Consistent)
open Magnetic.Word.Screen (Band)
open UniqueCFT.Report (Law)
open Magnetic.Word.Collar (Guard Guards Guarded small base)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m k s j B M : ℕ} {K : Channel (width m) A}
    {U : ℤ → Reference.Expansion ℕ A X} {l : Filter ℕ} {T : ℕ → ℕ}

structure Range (B j t H : ℕ) (u : Site) (S : Finset Site) : Prop where
  inside : S ⊆ box (Probe.size B j)
  height : j^3 ≤ H
  depth : t+1 ≤ B*j
  size : (H:ℝ) ≤ exp (B*(j:ℝ))
  position : ‖u‖ ≤ exp (B*(j:ℝ))

def Claim (K : Channel (width m) A)
    (U : ℤ → Reference.Expansion ℕ A X) (k M B s j : ℕ) :=
  ∀ x : X, ‖x‖ ≤ 1 → ∀ {t H : ℕ} {u : Site} {S : Finset Site},
  Range B j t H u S → ∀ (a : inputs K (ring u H) t ⊆ S) (L : Strip H),
  ∀ {I J : Type} [Fintype I] [Fintype J]
    (F : (↥S → A) → I → ℝ) (G : (↥S → A) → J → ℝ), L.Sides m t u F G →
    Survey.determinant K a F G U s (-(j:ℤ)) x k 2 ≤ exp (- (M:ℝ) * j)

def Variation (K : Channel (width m) A)
    (U : ℤ → Reference.Expansion ℕ A X) (M B s j : ℕ) :=
  ∀ {t H : ℕ} {u : Site} {S : Finset Site},
  Range B j t H u S → ∀ (a : inputs K (ring u H) t ⊆ S) (L : Strip H),
  ∀ {I J : Type} [Fintype I] [Fintype J]
    (F : (↥S → A) → I → ℝ) (G : (↥S → A) → J → ℝ), L.Sides m t u F G →
    Survey.shellVariation K a F G U s (-(j:ℤ)) ≤ exp (- (M:ℝ) * j)

structure Estimates (l : Filter ℕ) (T : ℕ → ℕ) (K : Channel (width m) A)
    (U : ℤ → Reference.Expansion ℕ A X) : Prop where
  variation : ∀ M B, ∃ d, ∀ᶠ s in l, ∀ j ∈ Icc d (T s), Variation K U M B s j
  determinant : ∀ k M B, ∃ d, ∀ᶠ s in l, ∀ j ∈ Icc d (T s), Claim K U k M B s j

variable [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A] (hi : Meet.Mixing.Interior K)
    {q : Letters A} {h n : ℕ} {C₀ R₀ S₀ : ℝ}

set_option maxHeartbeats 1800000 in
theorem claim (hc : Consistent U) (hq : Homogeneous q)
    (hu : ∀ S, Reads (entries q S) U s (-(j:ℤ))) (hp : ∀ S y, 0 < entries q S y)
    (h₁ : Collar.Costs U s j k 4 B R₀) (h₂ : Collar.Costs U s j k ((2*1+1)*2) B S₀)
    (hb : Collar.Bill B m j k 1 M h n C₀ R₀ S₀) (ha : Collar.Starts q U B m s j k n C₀)
    (hd : ∀ (t H N : ℕ), j^3 ≤ H → t+1 ≤ B*j → (H:ℝ) ≤ exp (B*(j:ℝ)) →
      ∀ (hH : H ≤ N) (b : Law A) (L : Strip H),
      2 * small j ≤ Band.gap k L.band * width (extent m t) ∧
      ∀ i : Fin (k+1), Paid (Ring.hide b (H/2) (power (Meet.Terminal.rule hi) t)) q hH
        (L.band.low i) (L.inside i) (base j ^ h)) :
    Claim K U k M B s j := by
  intro x hx t H u S hr a L I J _ _ F G hfg
  obtain ⟨N,hN,P,hP⟩ := Collar.placed m hr.depth hr.size hr.position
  let b := K.rule (fun _ => Classical.arbitrary A)
  let f : Kernel (↥S → A) I := ⟨F,hfg.left.1,hfg.left.2⟩
  let g : Kernel (↥S → A) J := ⟨G,hfg.right.1,hfg.right.2⟩
  obtain ⟨he,hg⟩ := hd t H N hr.height hr.depth hr.size hN b L
  obtain ⟨W,T,hW,hT⟩ := ha x hx
  obtain ⟨d,β,hβ,v,hv,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hm,hn,hf,hw⟩ := hb.pay
  have hs := hr.inside.trans (Critical.Cut.box_subset (Collar.inside B m j))
  rw [← Collar.base_pow]
  exact bound hi a hs P hN b f g L hq hP hfg hg hc (hu S) (hp S)
    (fun E => h₁ x hx S hr.inside E) hW hT hv hw he hn hf (Collar.base_pos _) h₃ hβ
    h₄ h₅ h₆ h₇ h₈ h₉ (fun E => (h₂ x hx S hr.inside E).trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip
end
