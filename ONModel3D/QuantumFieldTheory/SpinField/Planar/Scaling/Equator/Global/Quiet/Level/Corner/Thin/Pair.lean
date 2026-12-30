module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Four

/-! The four charges of two notches on a straight edge. Both changes
may extend on either side of the line. The two positive pieces are
bounded by disjoint roofs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Set
open Arm.Slot.Step.Jump
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open PulseWord.Algebra
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped ENNReal ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a w W h r c : ℝ} {A B : Set ℂ}

open Loop.Time Filter
open UniqueCFT.Entropy.Notch (opening opening_open opening_test upper_open)
open scoped Topology

variable {t : ℕ → ℝ} {V : Filter Light.Index} {f g : Profile} {k : ℝ≥0∞}

/-- The full algebra obtained by attaching a window from below to an
opening from above. -/
def layer (N : Net H) (f : Profile) (A : Set ℂ) :=
  join (planeNet N (opening f)) (planeNet N A)

/-- The upper part left when the two openings have been cut out. -/
def remainder (f g : Profile) : Set ℂ := Notch.upper (fun x => max (f x) (g x)) 0

/-- The four-corner charge of two planar openings. -/
def pair (G : Ground H) (f g : Profile) (A B : Set ℂ) : ℝ≥0∞ :=
  let D := planeNet G.net (remainder f g)
  chargeAt G.vacuum D (join D (layer G.net f A)) (layer G.net g B)

def Removed (G : Ground H) (f : Profile) : Prop :=
  PulseWord.Algebra.cap (G.net.cut 0).commutant (planeNet G.net (opening f)) =
    planeNet G.net (Notch.upper f 0)

theorem pair_le [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (hf : Roof f) (hg : Roof g) (hd : ∀ x, 0 < f x → 0 < g x → False) (hn : (opening g).Nonempty)
    (ra : Removed G f) (rb : Removed G g) (rc : Removed G (fun x => max (f x) (g x)))
    (ha : IsOpen A) (hb : IsOpen B) (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hs : ∀ z ∈ A, z.im < 0) (ht : ∀ z ∈ B, z.im < 0)
    (hxy : Sides G (opening f) (opening g) k) (hxb : Sides G (opening f) B k)
    (hya : Sides G (opening g) A k) (hab : Sides G A B k) :
    pair G f g A B ≤ k + k + (k + k) := by
  let N := (G.net.cut 0).commutant
  let D := planeNet G.net (remainder f g)
  let X := planeNet G.net (opening f)
  let Y := planeNet G.net (opening g)
  have h₁ : D = PulseWord.Algebra.cap (join N X) Y := by
    have hh := Eq.symm rc
    rw [opening_join q hf hg,PulseWord.Algebra.cap,← join_assoc] at hh
    exact hh
  have h₂ : join D X = planeNet G.net (Notch.upper g 0) :=
    upper_join q hf hg fun x hx => le_antisymm (not_lt.mp (hd _ hx)) (hg.nonneg x)
  have h₃ : join D Y = planeNet G.net (Notch.upper f 0) := by
    have hh := upper_join q hg hf fun x hx =>
      le_antisymm (not_lt.mp (fun hy => hd _ hy hx)) (hf.nonneg x)
    rw [show (fun x => max (g x) (f x)) = (fun x => max (f x) (g x)) from funext fun _ => max_comm ..] at hh
    exact hh
  have h₄ : N.commutant = G.net.cut 0 := VonNeumannAlgebra.commutant_commutant _
  have h₅ : N = planeNet G.net (below 0) := by
    rw [← Notch.half_dual q.motion,planeNet_above_zero]
  have ha' : planeNet G.net A ≤ N := (q.planar.isotone (show A ⊆ below 0 from hs)).trans_eq h₅.symm
  have hb' : planeNet G.net B ≤ N := (q.planar.isotone (show B ⊆ below 0 from ht)).trans_eq h₅.symm
  have hx : ∀ z ∈ opening f, 0 < z.im := fun _ hz => hz.1
  have hy : ∀ z ∈ opening g, 0 < z.im := fun _ hz => hz.1
  refine charge_four (vacuum q.unit) (opening_test G q.planar hg hn)
    (q.planar.matrix _ ha hA) (q.planar.matrix _ hb hB) ha' hb' h₁ (h₂.trans (Eq.symm rb))
    (h₃.trans (Eq.symm ra)) ?_ (hxy.2 hx) (hxb.2 hx) (hya.2 hy) ?_
  · rw [h₂,h₄]
    exact rejoin q hg
  · rw [h₄]
    exact hab.1 hs

/-- Simultaneous duality for the two single openings and their union. -/
theorem removed_pair (p : RoofDual G) (hf : Roof f) (hg : Roof g) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Removed G (s • f) ∧ Removed G (s • g) ∧
      Removed G (fun x => max ((s • f) x) ((s • g) x)) := by
  filter_upwards [p hf,p hg,p (hf.join hg),self_mem_nhdsWithin] with s ha hb hc hs
  refine ⟨ha,hb,?_⟩
  have he : s • (fun x => max (f x) (g x)) = (fun x => max ((s • f) x) ((s • g) x)) := by
    funext x
    exact mul_max_of_nonneg _ _ (le_of_lt hs)
  rwa [← he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
