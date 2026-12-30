module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Bound

/-! Moving the already observed part of the second opening into the
condition. The algebra of the first opening can be enlarged at the same
time, so the changing conditions need no regular boundary. -/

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

open Loop.Time
open UniqueCFT.Entropy.Notch (opening opening_open upper_open upper_half)

variable {t : ℕ → ℝ} {V : Filter Light.Index} {f g : Profile} {I J P Q Z : Set ℂ}

/-- Outside I and J the condition agrees with the reference region R.
The first increment is in I and the testing algebra is in J. -/
structure Changes (R I J P Q Z : Set ℂ) : Prop where
  first : IsOpen P
  second : IsOpen Q
  test : IsOpen Z
  mono : P ⊆ Q
  apart : Disjoint Q Z
  fixed : R \ P ⊆ I ∪ J
  extra : Q \ R ⊆ I ∪ J
  change : Q \ P ⊆ I
  probe : Z ⊆ J

theorem Changes.enlarge {R I' J' : Set ℂ} (h : Changes R I J P Q Z)
    (hi : I ⊆ I') (hj : J ⊆ J') : Changes R I' J' P Q Z :=
  ⟨h.first,h.second,h.test,h.mono,h.apart,h.fixed.trans (union_subset_union hi hj),
    h.extra.trans (union_subset_union hi hj),h.change.trans hi,h.probe.trans hj⟩

private theorem conditioned {Ω : H} {D X Y T A B C : VonNeumannAlgebra H}
    (v : Vacuum Ω) (ht : Approximable T) (hc : Approximable C)
    (hd : Apart (join D X) Y) (ha : Apart A C)
    (hlt : T ≤ Y) (hlc : C ≤ Y) (hm : join D T ≤ A) (hn : B ≤ join (join D X) T) :
    chargeAt Ω A B C ≤ chargeAt Ω D (join D X) Y := by
  have hs : Apart T C := ha.mono ((le_join_right _ _).trans hm) le_rfl
  have h₁ := hd.mono le_rfl hlt
  have h₂ := hd.mono le_rfl hlc
  have h₃ := v.recovery.split v.unit v.finite (adjoins Ω) (le_join_left D X) h₁ h₂ hs ht hc
  refine (chargeAt_le_of_interval v.unit hm hn ha (h₂.join_left hs)).trans ?_
  exact (le_add_left le_rfl).trans (h₃.symm.le.trans (chargeAt_mono _ _ _ (join_le.mpr ⟨hlt,hlc⟩)))

theorem window_join (q : Lower.Source G t V) (ha : IsOpen A) (hb : IsOpen B) :
    planeNet G.net (A ∪ B) = join (planeNet G.net A) (planeNet G.net B) :=
  le_antisymm (q.horizontal.join (t := 0) (ha.union hb) ha hb fun _ hz _ => hz)
    (join_le.mpr ⟨q.planar.isotone subset_union_left,q.planar.isotone subset_union_right⟩)

private theorem apart_remainder (hf : Roof f) (ha : A ⊆ below 0) :
    Disjoint (remainder f g) (opening f ∪ A) := by
  refine disjoint_left.mpr fun z hz hy => ?_
  have hu : max (f z.re) (g z.re) < z.im := by
    change max (f z.re) (g z.re) - 0 < z.im at hz
    rwa [sub_zero] at hz
  rcases hy with h | h
  · exact ((le_max_left _ _).trans_lt hu).not_ge h.2.le
  · exact (ha h : z.im < 0).not_ge ((hf.nonneg _).trans ((le_max_left _ _).trans hu.le))

theorem trim [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V)
    (hf : Roof f) (hg : Roof g) (ha : IsOpen A) (hb : IsOpen B)
    (hla : A ⊆ below 0) (hlb : B ⊆ below 0)
    (hd : Disjoint (opening f ∪ A) (opening g ∪ B))
    (hy : Bornology.IsBounded (opening g ∪ B)) (hz : Bornology.IsBounded Z)
    (h : Changes (above 0) I J P Q Z)
    (hi : ∀ z ∈ I, z.im ≠ 0 → z ∈ opening f ∪ A)
    (hj : ∀ z ∈ J, z.im ≠ 0 → z ∈ opening g ∪ B) :
    chargeAt G.vacuum (planeNet G.net P) (planeNet G.net Q) (planeNet G.net Z) ≤
      pair G f g A B := by
  let D := remainder f g
  let X := opening f ∪ A
  let Y := opening g ∪ B
  let T := P ∩ Y
  have ho : IsOpen D := upper_open (hf.join hg) _
  have hX : IsOpen X := (opening_open hf).union ha
  have hY : IsOpen Y := (opening_open hg).union hb
  have hT : IsOpen T := h.first.inter hY
  have hx₀ := apart_remainder (g := g) hf hla
  have hy₀ : Disjoint D Y := by
    have hh := apart_remainder (g := f) hg hlb
    rwa [remainder,show (fun x => max (g x) (f x)) = (fun x => max (f x) (g x))
      from funext fun _ => max_comm ..] at hh
  have hD : D ⊆ P := by
    intro z hz
    have hu : 0 < z.im := upper_half (hf.join hg) hz
    by_contra hn
    rcases h.fixed ⟨hu,hn⟩ with h | h
    · exact disjoint_left.mp hx₀ hz (hi z h hu.ne')
    · exact disjoint_left.mp hy₀ hz (hj z h hu.ne')
  have hZ : planeNet G.net Z ≤ planeNet G.net Y := by
    refine (q.horizontal.join (t := 0) h.test hY hY fun z hz hne => ?_).trans
      (join_le.mpr ⟨le_rfl,le_rfl⟩)
    exact .inl (hj _ (h.probe hz) hne)
  have hQ : planeNet G.net Q ≤ join (join (planeNet G.net D) (planeNet G.net X)) (planeNet G.net T) := by
    rw [← window_join q ho hX]
    refine (Lower.Scale.avoid_roof q.rigid q.horizontal (hf.join hg) h.second).trans
      (q.horizontal.join (t := 0) (h.second.inter (isOpen_ne_fun Complex.continuous_im
        ((hf.join hg).continuous.comp Complex.continuous_re))) (ho.union hX) hT ?_)
    rintro z ⟨hz,hf₀⟩ hn
    have branch (hz' : z ∈ X ∪ Y) : z ∈ (D ∪ X) ∪ T := by
      rcases hz' with hzx | hzy
      · exact .inl (.inr hzx)
      · refine .inr ⟨?_,hzy⟩
        by_contra hu
        exact disjoint_left.mp hd (hi z (h.change ⟨hz,hu⟩) hn) hzy
    rcases hn.lt_or_gt with he | he
    · rcases h.extra ⟨hz,fun h₀ => he.not_ge (show 0 < z.im from h₀).le⟩ with h₀ | h₀
      · exact branch (.inl (hi z h₀ hn))
      · exact branch (.inr (hj z h₀ hn))
    · rcases (show z.im ≠ max (f z.re) (g z.re) from hf₀).lt_or_gt with hh | hh
      · rcases lt_max_iff.mp hh with hx | hy
        · exact branch (.inl (.inl ⟨he,hx⟩))
        · exact branch (.inr (.inl ⟨he,hy⟩))
      · exact .inl (.inl (show max (f z.re) (g z.re) - 0 < z.im by rwa [sub_zero]))
  rw [pair,layer,layer,← window_join q (opening_open hf) ha,← window_join q (opening_open hg) hb]
  exact conditioned (vacuum q.unit) (q.planar.matrix T hT (hy.subset inter_subset_right))
    (q.planar.matrix Z h.test hz) ((q.planar.locality hy₀).join_left (q.planar.locality hd))
    (q.planar.locality (h.apart.mono_left h.mono))
    (q.planar.isotone inter_subset_right) hZ
    (join_le.mpr ⟨q.planar.isotone hD,q.planar.isotone inter_subset_left⟩) hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
