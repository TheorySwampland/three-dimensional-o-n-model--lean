module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Four
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Replace arbitrary changes inside two bands by complete roof
openings. Both disjoint changes and their union use the same fixed
vacuum window for their exact duals. -/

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
open UniqueCFT.Entropy.Notch (opening opening_open upper_half upper_open)
open Corner.Thin (layer remainder Changes slit InBand window_join)

variable {d b : ℝ} {k : ℝ≥0∞} {f g : Profile} {P Q Z : Set ℂ}

theorem trim (q : Lower.Source G τ ℱ) (v : Vacuum X)
    (hf : Cover c a r h f) (hg : Cover d b r h g) (hr : 0 < r) (hh : 0 < h)
    (hd : a+r+(b+r) < |c-d|)
    (hc : Changes (above 0) (slit c a (h/2)) (slit d b (h/2)) P Q Z) :
    chargeAt X (𝓜 P) (𝓜 Q) (𝓜 Z) ≤
      wings G X f g (box c (a+r) (-h) 0) (box d (b+r) (-h) 0) := by
  let D := remainder f g
  let L := opening f ∪ box c (a+r) (-h) 0
  let R := opening g ∪ box d (b+r) (-h) 0
  have ho : IsOpen D := upper_open (hf.roof.join hg.roof) _
  have hl : IsOpen L := (opening_open hf.roof).union (box_open _ _ _ _)
  have hu : IsOpen R := (opening_open hg.roof).union (box_open _ _ _ _)
  have hv : Bornology.IsBounded R := (hg.band hh).bounded
  have hi : Disjoint L R := (hf.band hh).disjoint (hg.band hh) hd
  have hx : Disjoint D L := Corner.Thin.apart_remainder hf.roof (fun _ hz => hz.2.2)
  have hy : Disjoint D R := by
    have hh' : Disjoint (remainder g f) R :=
      Corner.Thin.apart_remainder hg.roof (fun _ hz => hz.2.2)
    rwa [remainder,show (fun x => max (g x) (f x)) = (fun x => max (f x) (g x))
      from funext fun _ => max_comm ..] at hh'
  have h₀ : D ⊆ P := by
    intro z hz
    have he : 0 < z.im := upper_half (hf.roof.join hg.roof) hz
    by_contra hP
    rcases hc.fixed ⟨he,hP⟩ with h|h
    · exact disjoint_left.mp hx hz (hf.layers hr h he.ne')
    exact disjoint_left.mp hy hz (hg.layers hr h he.ne')
  have h₁ : 𝓜 Z ≤ 𝓜 R := by
    refine (q.horizontal.join (t := 0) hc.test hu hu
      (fun _ hz hn => .inl (hg.layers hr (hc.probe hz) hn))).trans (join_le.mpr ⟨le_rfl,le_rfl⟩)
  have h₂ : 𝓜 Q ≤ join (join (𝓜 D) (𝓜 L)) (𝓜 (P ∩ R)) := by
    rw [← window_join q ho hl]
    refine (Lower.Scale.avoid_roof q.rigid q.horizontal (hf.roof.join hg.roof) hc.second).trans
      (q.horizontal.join (t := 0) (hc.second.inter (isOpen_ne_fun Complex.continuous_im
        ((hf.roof.join hg.roof).continuous.comp Complex.continuous_re)))
          (ho.union hl) (hc.first.inter hu) ?_)
    rintro z ⟨hz,hz'⟩ hn
    by_cases hm : z ∈ L
    · exact .inl (.inr hm)
    by_cases hm' : z ∈ R
    · refine .inr ⟨by_contra fun hp => hm (hf.layers hr (hc.change ⟨hz,hp⟩) hn),hm'⟩
    have he : 0 < z.im := by
      by_contra h
      rcases hc.extra ⟨hz,h⟩ with hi|hi
      · exact hm (hf.layers hr hi hn)
      exact hm' (hg.layers hr hi hn)
    have hf' : f z.re ≤ z.im := not_lt.mp fun h => hm (.inl ⟨he,h⟩)
    have hg' : g z.re ≤ z.im := not_lt.mp fun h => hm' (.inl ⟨he,h⟩)
    exact .inl (.inl (show max (f z.re) (g z.re)-0 < z.im by
      rw [sub_zero]; exact lt_of_le_of_ne (max_le hf' hg') (Ne.symm hz')))
  rw [wings,layer,layer,← window_join q (opening_open hf.roof) (box_open _ _ _ _),
    ← window_join q (opening_open hg.roof) (box_open _ _ _ _)]
  exact Corner.Thin.conditioned v
    (q.planar.matrix _ (hc.first.inter hu) (hv.subset inter_subset_right))
    (q.planar.matrix _ hc.test ((Corner.Thin.slit_bounded _ _ _).subset hc.probe))
    ((q.planar.locality hy).join_left (q.planar.locality hi))
    (q.planar.locality (hc.apart.mono_left hc.mono)) (q.planar.isotone inter_subset_right) h₁
    (join_le.mpr ⟨q.planar.isotone h₀,q.planar.isotone inter_subset_left⟩) h₂

theorem above_charge [TopologicalSpace.SeparableSpace H] {ξ : ℝ → H} {T : ℝ}
    (q : Lower.Source G τ ℱ) (v : Vacuum (ξ T)) (hl : Disk.Rotation.Line G ξ)
    (h₁ : c ∈ Icc (3/2:ℝ) (5/2)) (h₂ : d ∈ Icc (3/2:ℝ) (5/2))
    (h₃ : a+r ≤ 1/8) (h₄ : b+r ≤ 1/8)
    (hb : 0 < b) (hh : 0 < h) (hr : 0 < r) (hd : a+r+(b+r) < |c-d|) (he : Clears G h)
    (ha : Rate G (ξ T) c (a+r) d (b+r) h k)
    (hz : Rate G (ξ T) d (b+r) c (a+r) h k)
    (hc : Changes (above 0) (slit c a (h/2)) (slit d b (h/2)) P Q Z) :
    chargeAt (ξ T) (𝓜 P) (𝓜 Q) (𝓜 Z) ≤ k+k+(k+k) := by
  obtain ⟨f,hf⟩ := cover c a hr hh
  obtain ⟨g,hg⟩ := cover d b hr hh
  have hf' := hf.place h₁ h₃
  have hg' := hg.place h₂ h₄
  refine (trim q v hf hg hr hh hd hc).trans
    (four q v hl hf hg hb hh hd (he _ hf.roof hf') (he _ hg.roof hg')
      (he _ (hf.roof.join hg.roof) ?_) ha hz)
  intro z h
  rcases lt_max_iff.mp (show z.im < max (f z.re) (g z.re) from h.2) with h'|h'
  · exact hf' ⟨h.1,h'⟩
  exact hg' ⟨h.1,h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
