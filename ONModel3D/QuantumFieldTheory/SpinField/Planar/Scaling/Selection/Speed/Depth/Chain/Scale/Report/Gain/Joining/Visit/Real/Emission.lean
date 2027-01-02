module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Shifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Congruence

/-! One update emits the full child likelihood even when the input table moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Flow.Slot (Mass)
open Placement (Layout)
open Recovery.Local (letter multiply)
open Recovery.Local.Probe (labels)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Full (Child probability)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u Δ σ : ℝ} {n m : ℕ}
    (S : Report.Step F u Δ σ m A Θ)
    (K : Reference.Channel (width m) A)
    {P : Probes n F u} {R : Family → Jet ℂ n}

variable {η : Wide} {l : ℝ} {L : Layout F u u (Report.zone m l).card}
    (h : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (hp : 0 < u) (U : Values n (A → Mass F u))
    (hc : Cells m 1 (Full.position m l) L)

set_option maxHeartbeats 700000
set_option maxRecDepth 4096

include h hr hp hc in
theorem output_bundle (T : Canopy F u m l) (d : ℕ)
    (ih : ∀ i, T.bundle η hA hu U K d i - letter U i ∈ kernel P) (c : A) :
    T.bundle η hA hu U K (d+1) c -
      ∑ a : Child m l → A, probability K c a •
        multiply n (L.product η hA hu) (fun i => letter U (a i)) ∈ kernel P := by
  have he := weighted_sum (P := P) univ
    (fun a : Child m l → A => multiply n (L.product η hA hu)
      (fun i => T.bundle η hA hu U K d (a i)))
    (fun a => multiply n (L.product η hA hu) (fun i => letter U (a i)))
    (probability K (r := l) c) (fun a _ => Local.Level.replaceAll h h hr L hA hu
      fun i => ih (a i))
  simpa only [sub_add_sub_cancel] using (kernel P).add_mem
    (bundle_step h hr hA hu hp U T hc (K := K) d c) he

include h hr hp hc in
theorem output_display (hl : ∃ p : ℤ, (width m:ℝ) = F.period^p) (d : ℕ) (hd : d = 0) (c : A) :
    Displays η hA hu U P (pitch m (d+1)) (crown m l (d+1))
      (emission K n l (d+1) c) (∑ a : Child m l → A, probability K c a •
        multiply n (L.product η hA hu) (fun i => letter U (a i))) := by
  let T := hc.canopy hu hl
  have ih (i) : T.bundle η hA hu U K d i - letter U i ∈ kernel P := by
    subst d
    exact bundle_zero h hr hA hu U T i
  have ht := output_bundle K h hr hA hu hp U hc T d ih c
  refine ⟨T.stage (d+1),fun z => algebraMap ℝ (Jet ℂ n) (privateLaw K l (d+1) z c),
    T.grid (d+1),fun _ => rfl,?_⟩
  simpa only [neg_sub,Canopy.bundle] using (kernel P).neg_mem ht

theorem weight_next [Nonempty A] (l : ℝ) (t : Letter.Pattern A)
    (z : ↥(children m l t.1) → A) :
    likelihood K l 1 (extend z) t = factors K t (covers_next m l t.1) z := by
  have h₀ (a : ↥(children m l t.1) → A) :
      likelihood K l 0 (extend z) ⟨_,a⟩ = if z = a then 1 else 0 :=
    likelihood_initial K ⟨_,a⟩ (Subset.refl _) z
  rw [likelihood_step]
  simp [h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
