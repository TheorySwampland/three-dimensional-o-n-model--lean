module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Moving

/-! The physical center fixes the norm for inverse iteration and
detects the root. On the moving laws it is enough to control the
local null space and the prediction of the selected seed columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}


open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Carrier.Contact (Words Follows)
open Speed.Depth.Radial.Magnetic.Actual.Pin (op_limit)

namespace Frame

variable {f : Frame x F} {N : ℕ} {u : f.Coordinates a N C} {M : F →L[ℝ] F}

variable {ι : Type} {l : Filter ι} {q : ι → Letters A} {y : ∀ i, Base β K (q i)}
    {g : ∀ i, Frame (y i) F} {v : ∀ i, (g i).Coordinates a N C} {R₁ : ι → F →L[ℝ] F}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : F ≃ₗ[ℝ] G}
    {κ : ℝ} [FiniteDimensional ℝ F]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem fitted (hp : Words l q p) (hk : 2 ≤ k) (hc : 0 < c)
    (hC : 0 < C) (hd : 0 < d) (he : 0 ≤ e) (hκ : 0 < κ) (hl : ∀ i, Lower (q i) κ)
    (w : f.Input k a N c C d e) (w' : ∀ i, (g i).Input k a N c C d e)
    (ht : w.coordinate.Updates) (hz : f.Detected)
    (hP : Change.Chart L B) (hs : Change.Rate L f.shift 0)
    (T : ι → F →L[ℝ] F) (hT : Tendsto T l (𝓝 (Change.linear f.shift)))
    (hR : ∀ i, Reads (w' i).coordinate (T i))
    (hfit : ∀ i, IsUnit (T i) ∧ Change.Rate L (Change.action (T i)) (d/2/2) ∧
      ∀ z, ‖Change.action (T i) z‖ ≤ (‖Change.linear f.shift‖+1)*‖z‖)
    (ha : ∀ z, Follows l q p (fun i => (g i).seed z) (f.seed z)) :
    ∃ r > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ i in l, Nonempty (Band (y i) k (a+a) r R) := by
  let P₀ := ‖Change.linear f.shift‖+1
  let R₀ := max C (max (B^2) P₀)
  have h₁ : C ≤ R₀ := le_max_left _ _
  have h₂ : B^2 ≤ R₀ := le_max_of_le_right (le_max_left _ _)
  have h₃ : P₀ ≤ R₀ := le_max_of_le_right (le_max_right _ _)
  have h₀ := hC.trans_le h₁
  let g' (i : ι) := (g i).refit (Change.action (T i))
  let hbase : f.Data k a N c R₀ d e :=
    w.data ht hP (input_rate (f := f) hd hs) (Change.forward f.shift) h₁ h₀.le h₂ h₃
  let hi (i : ι) : (g' i).Data k a N c R₀ d e :=
    ((w' i).refit (Change.action (T i))).data (P := P₀)
      ((hR i).refit (hfit i).1) hP (hfit i).2.1 (hfit i).2.2 h₁ h₀.le h₂ h₃
  exact Lifting.family (x := x) (y := y) (f := f) (g := g') hp hk hc h₀ hd he hκ hl
    hbase hi ha (Change.action_limit hT) hz

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem fitted_along {I : Type} {u : Filter I} {b : I → ι}
    (hb : Tendsto b u l) (hp : Words l q p) (hk : 2 ≤ k) (hc : 0 < c)
    (hC : 0 < C) (hd : 0 < d) (he : 0 ≤ e) (hκ : 0 < κ) (hl : ∀ i, Lower (q i) κ)
    (w : f.Input k a N c C d e) (w' : ∀ i, (g i).Input k a N c C d e)
    (ht : w.coordinate.Updates) (hz : f.Detected)
    (hP : Change.Chart L B) (hs : Change.Rate L f.shift 0)
    (T : ι → F →L[ℝ] F) (hT : Tendsto T l (𝓝 (Change.linear f.shift)))
    (hR : ∀ i, Reads (w' i).coordinate (T i))
    (ha : ∀ z, Follows l q p (fun i => (g i).seed z) (f.seed z))
    (hfit : ∀ i : I, IsUnit (T (b i)) ∧ Change.Rate L (Change.action (T (b i))) (d/2/2) ∧
      ∀ z, ‖Change.action (T (b i)) z‖ ≤ (‖Change.linear f.shift‖+1)*‖z‖) :
    ∃ r > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ i in u, Nonempty (Band (y (b i)) k (a+a) r R) := by
  have hwp : Words u (fun i => q (b i)) p := fun U z => (hp U z).comp hb
  have follow (z : F) : Follows u (fun i => q (b i)) p
      (fun i => (g (b i)).seed z) (f.seed z) := by
    intro ε hε
    obtain ⟨S,Y,W,hY,hX,hV⟩ := ha z ε hε
    exact ⟨S,Y ∘ b,W,fun w => (hY w).comp hb,hb.eventually hX,hV⟩
  exact fitted (l := u) (q := fun i => q (b i)) (x := x) (y := fun i => y (b i))
    (f := f) (g := fun i => g (b i)) hwp hk hc hC hd he hκ (fun i => hl (b i))
    w (fun i => w' (b i)) ht hz hP hs (fun i => T (b i)) (hT.comp hb)
    (fun i => hR (b i)) hfit follow

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem nearby [l.NeBot] (hp : Words l q p) (hk : 2 ≤ k) (hc : 0 < c)
    (hC : 0 < C) (hd : 0 < d) (he : 0 ≤ e) (hκ : 0 < κ) (hl : ∀ i, Lower (q i) κ)
    (w : f.Input k a N c C d e) (w' : ∀ i, (g i).Input k a N c C d e)
    (ht : w.coordinate.Updates) (hz : f.Detected)
    (hP : Change.Chart L B) (hs : Change.Rate L f.shift 0)
    (hu : LocalLimit l w.coordinate (fun i => (w' i).coordinate))
    (ha : ∀ z, Follows l q p (fun i => (g i).seed z) (f.seed z)) :
    ∃ r > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ i in l, ∀ b : Base β K (q i),
      Nonempty (Band b k (a+a) r R) := by
  obtain ⟨T,hT,hR⟩ := measured (y := y) (f := f) (g := g) hp hC.le hc hk w w' ht hu ha
  let P₀ := ‖Change.linear f.shift‖+1
  let J : Set ι := {i | IsUnit (T i) ∧ Change.Rate L (Change.action (T i)) (d/2/2) ∧
    ∀ z, ‖Change.action (T i) z‖ ≤ P₀*‖z‖}
  have hJ : J ∈ l := hP.neighborhood hs (half_pos (half_pos hd)) hT
  let b : J → ι := Subtype.val
  have hb : Tendsto b (comap b l) l := tendsto_comap
  refine Lifting.restrict (q := q) (k := k) (a := a+a) hJ (fun i => y i.val) ?_
  exact fitted_along (l := l) (b := b) (q := q) (y := y) (f := f) (g := g)
    hb hp hk hc hC hd he hκ hl w w' ht hz hP hs T hT hR ha (fun i => i.property)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
