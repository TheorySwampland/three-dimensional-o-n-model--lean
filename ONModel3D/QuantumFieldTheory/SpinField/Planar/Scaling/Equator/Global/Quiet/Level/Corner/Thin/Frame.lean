module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Reflection
public import UniqueCFT.Entropy.Pulse.NotchMotion
public import UniqueCFT.Conformal.Pressure.Opening.Cover

/-! Transport of a local aperture to a tilted plane. The remote test
can lie on either side of the cut. Only its projection to the tilted
plane is needed to check commutation with both boxes. -/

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
open Capped (TiltMotion)

variable {t : ℕ → ℝ} {V : Filter Light.Index} {hr : 0 < r}

/-- The algebra of a window in the tilted plane. -/
def panel {N : Net H} {Ω : H} (v : TiltMotion N Ω hr c) (A : Set ℂ) :=
  conjugate v.u (planeNet N A)

theorem panel_mono {N : Net H} {Ω : H} (v : TiltMotion N Ω hr c) : Monotone (panel v) :=
  fun _ _ h => conjugate_mono v.u (planeNet_monotone _ h)

theorem panel_le (q : Lower.Source G t V) (v : TiltMotion G.net G.vacuum hr c)
    {O : Set Point} (ho : IsOpen O) (ha : IsOpen A)
    (h : ∀ z ∈ A, tilt hr c (plane z) ∈ O) :
    panel v A ≤ G.net.alg O := by
  have hi := q.compatible ha (ho.preimage (tilt hr c).continuous) (by
    rintro _ ⟨z,hz,rfl⟩
    exact h z hz)
  have he := conjugate_mono v.u hi
  rwa [v.image _ (ho.preimage (tilt hr c).continuous),(tilt hr c).surjective.image_preimage] at he

theorem le_panel (q : Lower.Source G t V) (v : TiltMotion G.net G.vacuum hr c)
    (ha : IsOpen A) (hb : IsOpen B)
    (h : ∀ z ∈ B, (tilt hr c).symm (plane z) ∈ develop A) :
    planeNet G.net B ≤ panel v A := by
  rw [panel,v.window ha]
  refine q.compatible hb ((tilt hr c).isOpenMap _ (isOpen_develop ha)) ?_
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,h z hz,(tilt hr c).apply_symm_apply _⟩

theorem panel_split (q : Lower.Source G t V) (v : TiltMotion G.net G.vacuum hr c)
    (w d b : ℝ) : panel v (strip w (-d) b) ≤
      join (panel v (strip w 0 b)) (panel v (strip w (-d) 0)) := by
  rw [panel,panel,panel,← conjugate_join]
  refine conjugate_mono v.u (q.horizontal.join (t := 0) (strip_open _ _ _)
    (strip_open _ _ _) (strip_open _ _ _) fun z hz hn => ?_)
  rcases hn.lt_or_gt with h | h
  · exact .inr ⟨hz.1,hz.2.1,h⟩
  · exact .inl ⟨hz.1,h,hz.2.2⟩

/-- A cut covered by a single tilted opening. -/
theorem tilted_advance [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V) (v : TiltMotion G.net G.vacuum hr c)
    {d : ℝ} {f : Profile} {Q : VonNeumannAlgebra H} (hw : w ≤ W) (hd : d ≤ W)
    (h₁ : ∀ z ∈ strip W 0 W, tilt hr c (plane z) ∈ region f)
    (h₂ : ∀ z ∈ strip W (-W) 0, tilt hr c (plane z) ∈ opposite f)
    (hb : IsOpen B) (he : ∀ z ∈ B, (tilt hr c).symm (plane z) ∈ develop (ends W))
    (hm : G.net.cut f ≤ Q)
    (hq : Q ≤ join (G.net.cut f) (panel v (strip w (-d) 0))) :
    Advance G.vacuum (G.net.cut f) Q (planeNet G.net B) (fee G w W d) := by
  have hy := le_panel q v (ends_open W) hb he
  have ha (l u : ℝ) : Apart (panel v (strip W l u)) (planeNet G.net B) := by
    have hs : Disjoint (strip W l u) (ends W) :=
      disjoint_left.mpr fun _ hx hy => hx.1.not_ge (le_of_lt hy)
    exact ((q.planar.locality hs).conjugate v.u).mono le_rfl hy
  have hK : Apart (panel v (strip W (-W) 0)) (G.net.cut f) :=
    (panel_le q v (isOpen_opposite f) (strip_open _ _ _) h₂).trans (G.locality.opposite_le f)
  have hX : Approximable (panel v (strip w (-d) 0)) := by
    obtain ⟨_,hs⟩ := q.planar.matrix _ (strip_open w (-d) 0) (strip_bounded _ _ _)
    exact ⟨_,hs.conjugate v.u⟩
  refine advance (vacuum q.unit) hX (panel_le q v (isOpen_region f) (strip_open _ _ _) h₁)
    hK.symm (panel_mono v ?_) (ha _ _) (ha _ _) hm hq ?_
  · exact fun _ hz => ⟨hz.1.trans_le hw,(neg_le_neg hd).trans_lt hz.2.1,hz.2.2⟩
  · rw [panel,panel,panel,conjugate_commutant,chargeAt_fixed v.u q.unit v.fixed,
      reflected_fee q.motion q.unit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
