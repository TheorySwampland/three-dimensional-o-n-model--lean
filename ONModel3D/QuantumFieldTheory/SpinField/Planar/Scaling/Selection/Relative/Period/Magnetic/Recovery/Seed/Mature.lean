module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Weights

/-! Iterating the private law on a full active tree represents the original letter in the exterior quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child position probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {A : Layout F u u (Report.zone m l).card}
    (p : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (hu₀ : 0 < u)
    (U : Values n (J → Mass F u))
    (T : Canopy F u m l) (h : Cells m 1 (Full.position m l) A)

def Canopy.bundle (T : Canopy F u m l) (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (U : Values n (J → Mass F u)) (K : Reference.Channel (width m) J)
    (d : ℕ) (j : J) :=
  panel η hA hu U (T.stage d) fun z => algebraMap ℝ (Jet ℂ n) (privateLaw K l d z j)

include p hr in
theorem bundle_zero (j : J) :
    T.bundle η hA hu U K 0 j - letter U j ∈ kernel P := by
  rw [mem_kernel]
  intro O ho
  rw [pair_sub,sub_eq_zero]
  have he : OnGrid (crown m l 0) (T.stage 0) 1 := by
    simpa only [pitch,pow_zero,inv_one] using T.grid 0
  simpa only [Canopy.bundle,privateLaw,chance,Function.comp_apply,apply_ite,
    map_one,map_zero] using pin_panel p hr hA hu ho U j (crown_zero m l)
      (tipSite Fin.elim0) he

include p hr h hu₀ in
theorem bundle_step (d : ℕ) (j : J) :
    T.bundle η hA hu U K (d+1) j -
      ∑ a : Child m l → J, probability K j a •
        multiply n (A.product η hA hu) (fun i => T.bundle η hA hu U K d (a i))
      ∈ kernel P := by
  rw [mem_kernel]
  intro O ho
  rw [pair_sub,sub_eq_zero]
  symm
  let f (a : Child m l → J) (i : Child m l) (z : ↥(crown m l d) → J) :=
    algebraMap ℝ (Jet ℂ n) (privateLaw K l d z (a i))
  unfold Canopy.bundle
  refine superpose (P := P) (O := O) hA hu U univ (probability K j)
    (fun a z => ∏ i, f a i (shiftedWord (parent_shift m l d) z i))
    _ ?_ _ ?_
  · intro z
    simp only [f,private_step,map_sum,map_mul,map_prod]
    exact sum_congr rfl fun a _ => (Algebra.smul_def _ _).symm
  intro a _
  have hf := h.nested (Y := fun _ => crown m l d) (B := fun _ => T.stage d) (fun _ => T.grid d)
  exact tiled hf (pitch_pos m (d+1)) hu₀ (parent_shift m l d) (T.grid (d+1))
    p hr hA hu hu ho U (f a)

include p hr h hu₀ in
theorem mature (hk : ∀ j, (∑ a : Child m l → J, probability K j a •
    multiply n (A.product η hA hu) (fun i => letter U (a i))) - letter U j ∈ kernel P)
    (d : ℕ) (j : J) :
    T.bundle η hA hu U K d j - letter U j ∈ kernel P := by
  induction d generalizing j with
  | zero => exact bundle_zero p hr hA hu U T j
  | succ d ih =>
    have hh := weighted_sum (P := P) univ
      (fun a : Child m l → J => multiply n (A.product η hA hu)
        (fun i => T.bundle η hA hu U K d (a i)))
      (fun a => multiply n (A.product η hA hu) (fun i => letter U (a i)))
      (probability K j)
      (fun a _ => Local.Level.replaceAll p p hr A hA hu fun i => ih (a i))
    simpa only [sub_add_sub_cancel] using (kernel P).add_mem
      ((kernel P).add_mem (bundle_step p hr hA hu hu₀ U T h (K := K) d j) hh) (hk j)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
