module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Defect.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Supermodularity of the averaged first variation for separated polar
changes. The circular estimate fixes the vacuum tolerance for all base
radii at once. Both allowance terms fit between two shifted disk readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape

open Filter Metric Real Set
open scoped Topology

variable {a b α β c d r s t h B C K L ε : ℝ} {z : ℂ}

open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {f g u : C(Circle, ℝ)}

open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Mix (reading reading_unit reading_mono reading_nonneg Admissible)
open Corner.Average (OrderedLayer Window GapSuper)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x Ω : H} {M : VonNeumannAlgebra H} {η : ℝ → ℝ}

open Corner.Chart (Circular)
open Defect (Regional)
open Average (Rising)

private theorem lower_disk (hL : ‖u‖ ≤ L) (hh : 0 < h) (a b r : ℝ) :
    region a b (r-L*h) 0 ⊆ region a b r (h • u) := by
  refine region_mono fun z => ?_
  have he : |u z| ≤ L := (u.norm_coe_le_norm z).trans hL
  change r-L*h+0 ≤ r+h*u z
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp he).1 hh.le]

private theorem upper_disk (hL : 1+‖u‖ ≤ L) (hh : 0 < h) (hd : d ≤ h) (a b r : ℝ) :
    region a b (r+d) (h • u) ⊆ region a b (r+L*h) 0 := by
  refine region_mono fun z => ?_
  have he : |u z| ≤ ‖u‖ := u.norm_coe_le_norm z
  change r+d+h*u z ≤ r+L*h+0
  linarith only [hd,mul_le_mul_of_nonneg_left (abs_le.mp he).2 hh.le,
    mul_le_mul_of_nonneg_left hL hh.le]

private theorem rising (w : Zone a b) {k : Set ℂ → ℝ}
    (hk : Defect.Small (ball 0 (radius b)) k ε) : Rising (fun r => k (region a b r 0)) ε :=
  ⟨fun _ s h => hk.mono (region_mono fun _ => add_le_add h le_rfl) (w.region_subset s 0),
    fun r => hk.nonneg (w.region_subset r 0),fun r => hk.bound (w.region_subset r 0)⟩

theorem gap_super (w : Room a b α β) (hη : Window η α β K)
    (hΩ : ‖G.vacuum‖ = 1) (hx : Admissible (outer G b) x G.vacuum)
    (hc : Circular G) (hd : Regional (planeNet G.net) (ball 0 (radius b)) x G.vacuum) :
    GapSuper (value G x a b) η := by
  intro u f g p i j hi hij hj hf hg h₁ h₂ h₃
  have e : Edges u f g p i j := ⟨hi,hij,hj,hf,hg,h₁,h₂,h₃⟩
  obtain ⟨c,cp,hch⟩ := e.changes w
  let L := 1 + ‖u+f+g‖ + ‖u‖
  have hl : ‖u‖ ≤ L := le_add_of_nonneg_left (by positivity)
  have hu : 1 + ‖u+f+g‖ ≤ L := le_add_of_nonneg_right (norm_nonneg _)
  have hA := w.toZone.inside (left_mem_Icc.mpr w.lt.le)
  refine (w.ordered hΩ hx).super hη ((norm_nonneg _).trans hl) fun ε hε => ?_
  obtain ⟨δ,hδ,k,hk,hr⟩ := hd ε hε
  filter_upwards [self_mem_nhdsWithin,hch,hc (z := p) hi hij hj (radius_pos hA) cp hδ]
    with h hh he hq
  have hp : 0 < h := hh
  refine ⟨fun r => k (region a b r 0),rising w.toZone hk,?_⟩
  intro d hd r hR
  let E := region a b r (h • u)
  let A := region a b (r+d) (h • u)
  let B := region a b (r+d) (h • (u+f+g))
  have hb : B ⊆ ball 0 (radius b) := w.region_subset _ _
  have hf' : region a b r (h • (u+f)) ⊆ B :=
    (region_mono fun _ => add_le_add (le_add_of_nonneg_right hd.1.le) le_rfl).trans
      (enlarge _ _ _ hp hg)
  have hg' : region a b r (h • (u+g)) ⊆ B := by
    unfold B
    rw [add_right_comm u f g]
    exact (region_mono fun _ => add_le_add (le_add_of_nonneg_right hd.1.le) le_rfl).trans
      (enlarge _ _ _ hp hf)
  have ha : A ⊆ B := (enlarge _ _ _ hp hf).trans (enlarge _ _ _ hp hg)
  have ha' : radius a ≤ radius r := (radius_strict hA
    (w.toZone.inside (w.inside hR)) (w.lower.trans hR.1)).le
  have hv := hr (he r hR d hd) hf' hg' ha hb h hp (hq _ ha')
  have ht : k B ≤ k (region a b (r+L*h) 0) :=
    hk.mono (upper_disk hu hp hd.2.le _ _ _) (w.region_subset _ _)
  have ht' : k (region a b (r-L*h) 0) ≤ k E :=
    hk.mono (lower_disk hl hp _ _ _) (w.region_subset _ _)
  exact hv.trans (add_le_add le_rfl (sub_le_sub ht ht'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape
