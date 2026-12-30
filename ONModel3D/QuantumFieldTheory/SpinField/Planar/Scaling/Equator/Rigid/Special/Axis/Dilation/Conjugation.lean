module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Conjugation.Plane

/-! An antiunitary that preserves the plane algebras and reverses real time
is a geometric time reversal of the whole net and of all translations. The
translations follow from the reflection of the wedge, since the product of
both conjugations is unitary and reflects one spatial axis. In particular
complex conjugation of the physical space commutes with its dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Pulse (railFrame)
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Pulse (RailMotion)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Loop.Time.Lower.Surface (slice sectionAt section_open stage field stage_le field_le)
open Critical Filter MeasureTheory StatisticalMechanics NonGaussian Set
open MagneticNet
open scoped Topology

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : Translation E} {N : Set ℂ → VonNeumannAlgebra E} {J : Conjugation E}

theorem past_slice (s : ℝ) (z : ℂ) : past (slice s z) = slice (-s) z := by
  ext <;> simp [past, slice, ofSpaceTime]
  ring

theorem past_past (p : Point) : past (past p) = p := rfl

theorem past_section (s : ℝ) (O : Set Point) : sectionAt (-s) (past '' O) = sectionAt s O := by
  ext z
  constructor
  · rintro ⟨p,hp,he⟩
    change slice s z ∈ O
    have h := congrArg past he
    rw [past_past, past_slice, neg_neg] at h
    rwa [← h]
  · intro hz
    exact ⟨slice s z, hz, past_slice s z⟩

/-- Time reversal of the plane algebras gives time reversal of the spacetime algebras. -/
theorem field_reverse (hN : ∀ D, IsOpen D → J.image (N D) = N D)
    (hT : ∀ (s : ℝ) x, J.act (T.op (slice s 0) x) = T.op (slice (-s) 0) (J.act x))
    {O : Set Point} (hO : IsOpen O) : J.image (field T N O) = field T N (past '' O) := by
  have hle {O : Set Point} (hO : IsOpen O) : field T N O ≤ J.image (field T N (past '' O)) := by
    refine field_le.mpr fun s X hX => ?_
    rw [Conjugation.mem_image]
    refine stage_le T N (-s) (past '' O) ?_
    rw [past_section]
    have hY := mem_conjugate.mp hX
    refine mem_conjugate.mpr ?_
    have hc : (translation T (slice (-s) 0)).conjStarAlgEquiv.symm (J.push X) =
        J.push ((translation T (slice s 0)).conjStarAlgEquiv.symm X) := by
      apply ContinuousLinearMap.ext
      intro x
      change T.op (-slice (-s) 0) (J.act (X (J.act (T.op (slice (-s) 0) x)))) =
        J.act (T.op (-slice s 0) (X (T.op (slice s 0) (J.act x))))
      have hn (s : ℝ) : -slice s 0 = slice (-s) 0 := by
        ext <;> simp [slice, ofSpaceTime]
      rw [hn, hn, hT, neg_neg, hT, neg_neg]
    rw [hc, ← Conjugation.mem_image, hN _ (section_open s hO)]
    exact hY
  have ho : IsOpen (past '' O) := by
    have hi : Function.Involutive past := past_past
    rw [hi.image_eq_preimage_symm]
    exact hO.preimage (by unfold past; fun_prop)
  refine le_antisymm (fun X hX => ?_) ?_
  · have h := hle hO (J.mem_image.mp hX)
    rwa [Conjugation.mem_image, Conjugation.push_twice] at h
  · have h := hle ho
    rwa [image_image, show (fun p => past (past p)) '' O = O from image_id' O] at h

end Field

section Translate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {S : Motion E} {J : Conjugation E}

/-- Time reversal of the net reverses all translations. -/
theorem reverse_translate (ht : T.Covariant G.net.alg) (hv : ∀ p, T.op p G.vacuum = G.vacuum)
    (hs : Null.Spectrum T) (hS : Shear.Implements G T Swap.exchange S) (hS2 : S * S = 1)
    (K : Kinematics G) (hj : J.act G.vacuum = G.vacuum)
    (hi : ∀ O, IsOpen O → J.image (G.net.alg O) = G.net.alg (past '' O)) (p : Point) (x : E) :
    J.act (T.op p x) = T.op (past p) (J.act x) := by
  let W := mirror G.base
  let V : Motion E := W.act.trans J.act
  have hW : W.act G.vacuum = G.vacuum := modularConjugation_vacuum G.base.1 G.base.2
  have hreflect (O : Set Point) : reflect ⁻¹' O = reflect '' O := by
    have h : Function.Involutive reflect := fun p => by simp [reflect]
    exact (congrFun h.image_eq_preimage_symm O).symm
  let R : RailMotion G.net G.vacuum 0 := {
    op := V
    fixes := by
      change J.act (W.act G.vacuum) = _
      rw [hW, hj]
    image O hO := by
      have ho : IsOpen (reflect ⁻¹' O) := hO.preimage (by unfold reflect; fun_prop)
      have h : conjugate V (G.net.alg O) = J.image (W.image (G.net.alg O)) := by
        ext X
        have hsymm (C : Conjugation E) (v : E) : C.act.symm v = C.act v :=
          C.act.symm_apply_eq.mpr (C.twice v).symm
        have hX : V.conjStarAlgEquiv.symm X = W.push (J.push X) := by
          apply ContinuousLinearMap.ext
          intro y
          change W.act.symm (J.act.symm (X (J.act (W.act y)))) = W.act (J.act (X (J.act (W.act y))))
          rw [hsymm, hsymm]
        rw [mem_conjugate, Conjugation.mem_image, Conjugation.mem_image, hX]
      rw [h, K.mirror_image O hO, hi _ ho, hreflect, image_image]
      congr 1
      refine image_congr fun p _ => ?_
      simp [past, reflect, railFrame] }
  have h := rail_translate ht hv hs hS hS2 R (reflect p) (W.act x)
  change J.act (W.act (T.op (reflect p) (W.act x))) = T.op _ (J.act (W.act (W.act x))) at h
  have hm := (Null.translate ht hv hs).2 (reflect p) (W.act x)
  change W.act _ = T.op _ (W.act (W.act x)) at hm
  rw [hm, W.twice] at h
  have h₁ : reflect (reflect p) = p := by simp [reflect]
  have h₂ : railFrame 0 (reflect p) = past p := by simp [railFrame, reflect, past]
  rwa [h₁, h₂] at h

end Translate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "G" => Recovery.Plane.Physical.ground hν hS ha hl hn hu hW ht he
local notation "T" => Recovery.Plane.Cone.Physical.translation hν hW (ht.mono_left hu)
local notation "Θ" => Reality.plane hν (Equator.Loop.Time.Light.Plane.nested_le U hW) (ht.mono_left hu)

/-- Complex conjugation of the physical space is the time reversal of the net. -/
theorem physical_reverse (O : Set Point) (hO : IsOpen O) :
    (Θ).image ((G).net.alg O) = (G).net.alg (past '' O) := by
  have ho : IsOpen (past '' O) := by
    have hi : Function.Involutive past := past_past
    rw [hi.image_eq_preimage_symm]
    exact hO.preimage (by unfold past; fun_prop)
  change (Θ).image (Equator.Loop.Time.Lower.Surface.field _ _ (interior O)) =
    Equator.Loop.Time.Lower.Surface.field _ _ (interior (past '' O))
  rw [hO.interior_eq, ho.interior_eq]
  refine field_reverse (fun D _ => Reality.plane_net _ _ _ D) (fun s x => ?_) hO
  rw [Recovery.Plane.Cone.Physical.translation_time, Recovery.Plane.Cone.Physical.translation_time]
  exact Reality.plane_time _ _ _ s x

theorem physical_reverse_translate (K : Kinematics G) (p : Point) (x) :
    (Θ).act ((T).op p x) = (T).op (past p) ((Θ).act x) := by
  let g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  exact reverse_translate g.covariant
    (Recovery.Plane.Cone.Physical.translation_vacuum hν hW (ht.mono_left hu))
    (Null.spectrum hν hW (ht.mono_left hu)) (Swap.implements g)
    (LinearIsometryEquiv.ext (Equator.Loop.Time.Lower.Symmetry.Flip.swap.shift_twice hν hW
      (ht.mono_left hu))) K (Reality.plane_origin _ _ _)
    (physical_reverse hν hS ha hl hn hu hW ht he) p x

/-- Complex conjugation commutes with the dilation of the physical net. -/
theorem physical_conjugate (K : Kinematics G) (h : Speed G T) (r : ℝ) (x) :
    (Θ).act (dilation h.future r x) = dilation h.future r ((Θ).act x) := by
  obtain ⟨V,hV⟩ := physical_space hν hS ha hl hn hu hW ht he K
  exact h.reversal hV _ (Reality.plane_origin _ _ _)
    (physical_reverse hν hS ha hl hn hu hW ht he _ forward_open) r x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
