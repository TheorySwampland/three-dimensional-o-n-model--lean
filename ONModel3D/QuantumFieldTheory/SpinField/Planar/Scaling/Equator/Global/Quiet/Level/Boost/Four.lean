module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Split
import Mathlib.Tactic.Linarith

/-! Use the advance on either side of the equator. This only
uses the source vector and its line reflection, including when a
finite internal test is kept throughout the advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open UniqueCFT.Entropy
open UniqueCFT.Entropy.Notch (opening opening_open opening_test)
open UniqueCFT.Entropy.Pulse (planeNet_above_zero)
open Corner.Thin (InBand layer remainder Removed opening_join upper_join rejoin)
open scoped ComplexConjugate

variable {d b : ℝ} {k : ℝ≥0∞} {f g : Profile}

/-- A one-sided advance. The remote set can lie on either side. -/
def Rate (G : Ground H) (X : H) (c a d b h : ℝ) (k : ℝ≥0∞) : Prop :=
  ∀ A B : Set ℂ, IsOpen A → IsOpen B → A ⊆ box c a 0 h → InBand d b h B →
    Advance X (planeNet G.net (below 0))
      (join (planeNet G.net (below 0)) (planeNet G.net A)) (planeNet G.net B) k

theorem Rate.mirror {ξ : ℝ → H} {T : ℝ}
    (v : Vacuum (ξ T)) (hl : Disk.Rotation.Line G ξ) (p : Rate G (ξ T) c a d b h k)
    (ha : IsOpen A) (hb : IsOpen B) (hs : A ⊆ box c a (-h) 0) (hy : InBand d b h B) :
    Advance (ξ T) (G.net.cut 0) (join (G.net.cut 0) (𝓜 A)) (𝓜 B) k := by
  have he := p (conj ⁻¹' A) (conj ⁻¹' B) (ha.preimage Complex.continuous_conj)
    (hb.preimage Complex.continuous_conj) (fun z hz => by
      have ht := hs hz
      exact ⟨ht.1,by simpa using ht.2.2,by simpa using ht.2.1⟩)
    (fun z hz => by simpa using hy (conj z) hz)
  obtain ⟨U,-,hfix,him⟩ := hl
  have hh := he.conjugate v.unit U (hfix T)
  have hm (S : Set ℂ) (ho : IsOpen S) : conjugate U (𝓜 (conj ⁻¹' S)) = 𝓜 S := by
    rw [him _ (ho.preimage Complex.continuous_conj),Set.image_preimage_eq _
      (show Function.Surjective (conj : ℂ → ℂ) from fun z => ⟨conj z,by simp⟩)]
  have h₁ : below 0 = conj ⁻¹' above 0 := by
    ext z
    change z.im < 0 ↔ 0 < (conj z).im
    simp
  rwa [conjugate_join,h₁,hm _ above_open,hm _ ha,hm _ hb,planeNet_above_zero] at hh

def wings (G : Ground H) (X : H) (f g : Profile) (A B : Set ℂ) :=
  let D := planeNet G.net (remainder f g)
  chargeAt X D (join D (layer G.net f A)) (layer G.net g B)

theorem four [TopologicalSpace.SeparableSpace H] {ξ : ℝ → H} {T : ℝ}
    (q : Lower.Source G τ ℱ) (v : Vacuum (ξ T)) (hl : Disk.Rotation.Line G ξ)
    (hf : Cover c a r h f) (hg : Cover d b r h g)
    (hb : 0 < b) (hh : 0 < h) (hd : a+r+(b+r) < |c-d|)
    (ra : Removed G f) (rb : Removed G g) (rc : Removed G (fun x => max (f x) (g x)))
    (ha : Rate G (ξ T) c (a+r) d (b+r) h k)
    (hz : Rate G (ξ T) d (b+r) c (a+r) h k) :
    wings G (ξ T) f g (box c (a+r) (-h) 0) (box d (b+r) (-h) 0) ≤ k+k+(k+k) := by
  let D := 𝓜 (remainder f g)
  let N := (G.net.cut 0).commutant
  let Y := 𝓜 (opening g)
  let Z := 𝓜 (opening f)
  have he : ∀ x, 0 < f x → 0 < g x → False := by
    intro x hx hy
    have hu := hf.support x hx
    rw [abs_sub_comm] at hu
    linarith only [hu,hg.support x hy,hd,abs_sub_le c x d]
  have h₁ : D = PulseWord.Algebra.cap (join N Z) Y := by
    have hq := Eq.symm rc
    rw [opening_join q hf.roof hg.roof,PulseWord.Algebra.cap,← join_assoc] at hq
    exact hq
  have h₂ : join D Z = 𝓜 (Notch.upper g 0) :=
    upper_join q hf.roof hg.roof fun x hx => le_antisymm (not_lt.mp (he _ hx)) (hg.roof.nonneg x)
  have h₃ : join D Y = 𝓜 (Notch.upper f 0) := by
    have hu := upper_join q hg.roof hf.roof fun x hx =>
      le_antisymm (not_lt.mp (fun hy => he _ hy hx)) (hf.roof.nonneg x)
    rw [show (fun x => max (g x) (f x)) = (fun x => max (f x) (g x))
      from funext fun _ => max_comm ..] at hu
    exact hu
  have h₄ : N.commutant = G.net.cut 0 := VonNeumannAlgebra.commutant_commutant _
  have h₅ : N = 𝓜 (below 0) := by rw [← Notch.half_dual q.motion,planeNet_above_zero]
  have hlow (x w : ℝ) : 𝓜 (box x w (-h) 0) ≤ N := by
    rw [h₅]
    exact q.planar.isotone fun _ hx => hx.2.2
  refine charge_four v (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) (opening_test G q.planar hg.roof (hg.point hb hh))
    (q.planar.matrix _ (box_open _ _ _ _) (box_bounded _ _ _ _))
    (q.planar.matrix _ (box_open _ _ _ _) (box_bounded _ _ _ _))
    (hlow c (a+r)) (hlow d (b+r)) h₁ (h₂.trans (Eq.symm rb)) (h₃.trans (Eq.symm ra))
    ?_ ?_ ?_ ?_ ?_
  · rw [h₂,h₄]
    exact rejoin q hg.roof
  · rw [h₅]
    exact ha _ _ (opening_open hf.roof) (opening_open hg.roof) hf.inside
      (fun _ hy => hg.band hh _ (.inl hy))
  · rw [h₅]
    exact ha _ _ (opening_open hf.roof) (box_open _ _ _ _) hf.inside
      (fun _ hy => hg.band hh _ (.inr hy))
  · rw [h₅]
    exact hz _ _ (opening_open hg.roof) (box_open _ _ _ _) hg.inside
      (fun _ hy => hf.band hh _ (.inr hy))
  rw [h₄]
  exact ha.mirror v hl (box_open _ _ _ _) (box_open _ _ _ _) Subset.rfl
    (fun _ hy => hg.band hh _ (.inr hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
