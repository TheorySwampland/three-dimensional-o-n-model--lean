module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Horizontal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Extend
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Horizontal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Moving
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Extend the shifted corner readings through the spectral tube.
A single pair of bounded vectors controls every lattice displacement
used by the interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics hiding translate translate_add
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open CenterPlane
open Mirror
open Mirror.Time (Block Span Tested TestedSpan)
open Recovery.Plane.Sheet.Mirror (half reflection)
open Recovery.Plane.Sheet.Mirror.Time (Bounded translate translate_add translate_side translated_bounded)
open Light.Frequency (displacedSample)
open Lower.Corner (along along_zero translate_shift shifted_reading Tube Triple position node tangent
  tangent_zero across_position rescale rescale_node rescale_room)
open Surface.Plane.Cone (spatial)
open scoped ComplexConjugate ComplexInnerProductSpace

theorem moving (β : Band) {m n : ℤ} {L : ℕ} (hL : 0 < L)
    {x y : Whole β} (hx : Word.Prepared β false (0 : Fin 2).succ m x)
    (hy : Word.Prepared β false (0 : Fin 2).succ m y)
    {P Q : Whole β →L[ℂ] Whole β} (p : Tested β true (0 : Fin 2).succ n P)
    (q : Tested β false (0 : Fin 2).succ m Q) :
    ∃ F G : Config → ℂ, Bounded F ∧ Bounded G ∧
      Measurable[observed 2 (half false (0 : Fin 2).succ m)] F ∧
      Measurable[observed 2 (half true (0 : Fin 2).succ n)] G ∧
      ‖∫ σ, F σ * conj (F (reflection (0 : Fin 2).succ m σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1 ∧
      ‖∫ σ, G σ * conj (G (reflection (0 : Fin 2).succ n σ)) ∂(XY.freeState β).toMeasure‖ ≤ 1 ∧
      ∀ (v : Site) (hv : v 0 = 0) (j : ℤ), j ≠ 0 → j.natAbs < L →
        displacedSample (step β) (Cone.spatial β v hv * P * Cone.spatial β (-v) (by simp [hv]))
          Q x y L j = ∫ σ, F σ * translate (-2*j) G (shift v σ) ∂(XY.freeState β).toMeasure := by
  obtain ⟨a, A, _, ⟨s⟩, rfl⟩ := hx
  obtain ⟨b, B, ⟨e⟩, _, rfl⟩ := hy
  have haxis : (0 : Fin 2).succ ≠ 0 := Fin.succ_ne_zero _
  let W := (s.comp haxis q.toTestedSpan hL).comp haxis e hL
  let G := translate ((a : ℤ) + 2*L) p.value
  refine ⟨W.value, G, W.bounded, translated_bounded _ p.bounded, W.side,
    translate_side haxis _ p.side, W.reflection_integral,
    Axial.translated_reflection_integral haxis p _, ?_⟩
  intro v hv j hj hjL
  obtain ⟨pv, hpv⟩ := block_move p.toBlock v hv
  let k := j.natAbs
  have hk : 0 < k := by
    change 0 < j.natAbs
    omega
  have hkL : k < L := hjL
  have hl : 0 < L-k := Nat.sub_pos_of_lt hkL
  have hstar : star (star A) = A := star_star A
  have hmid : translate (-2*j) G = translate (-2*j + ((a : ℤ) + 2*L)) p.value :=
    translate_add _ _ _
  have hW (σ : Config) : W.value σ = s.value σ * translate (a + 2*L : ℕ) q.value σ *
      translate (a + 2*L + 2*L : ℕ) e.value σ := by
    simp only [W, TestedSpan.comp, Span.comp_value, Nat.add_zero]
    rfl
  by_cases hpos : 0 ≤ j
  · have h₁ : ((a + 2*(L-k) : ℕ) : ℤ) = -2*j + ((a : ℤ) + 2*L) := by
      have he : (k : ℤ) = j := by rw [show k = j.natAbs from rfl, Int.natCast_natAbs, abs_of_nonneg hpos]
      omega
    have h₂ : a + 2*(L-k) + 2*k = a + 2*L := by omega
    have hi := Axial.word_integral s.toSpan pv q.toBlock e.toSpan hl hk hL
    rw [hstar] at hi
    rw [displacedSample, ite_eq_left hpos, ← hi]
    apply integral_congr_ae
    refine .of_forall fun σ => ?_
    change _ = W.value σ * translate (-2*j) G (shift v σ)
    rw [h₂, h₁, hW σ, hmid, hpv, translate_shift]
    simp only [Function.comp_apply]
    ring
  · have h₁ : ((a + 2*L + 2*k : ℕ) : ℤ) = -2*j + ((a : ℤ) + 2*L) := by
      have he : (k : ℤ) = -j := by
        rw [show k = j.natAbs from rfl, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hpos)]
      omega
    have h₂ : a + 2*L + 2*k + 2*(L-k) = a + 2*L + 2*L := by omega
    have hi := Axial.word_integral s.toSpan q.toBlock pv e.toSpan hL hk hl
    rw [hstar] at hi
    rw [displacedSample, ite_eq_right hpos, ← hi]
    apply integral_congr_ae
    refine .of_forall fun σ => ?_
    change _ = W.value σ * translate (-2*j) G (shift v σ)
    rw [h₂, h₁, hW σ, hmid, hpv, translate_shift]
    simp only [Function.comp_apply]
    ring

section
variable {p η a : ℝ} {N k : ℕ}

theorem extend (β : Band) (h : Full β p η) (hη : 0 < η) (hN : 0 < N)
    (hk : 2*a*(N:ℝ) ≤ k) (b : ℝ) {x y : Whole β} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ F : Triple → ℂ, Tube p F ∧
      ∀ (i j : ℕ) (l : ℤ), ‖F (node a b N i j l) - inner ℂ x
        (spatial β (tangent j l) (by simp) ((forward β ^ (k+2*i)) y))‖ ≤
          Real.exp (-(2*a*η)*(N:ℝ)) := by
  obtain ⟨f,hf,he⟩ := h x y hx hy
  refine ⟨f ∘ rescale a b k N,⟨hf.entire.comp (by unfold rescale; fun_prop),?_⟩,?_⟩
  · exact fun _ _ _ hu => hf.bound _ _ _ (rescale_room hk b hu)
  intro i j l
  have hv : position k i j l 0 = ((k+2*i:ℕ):ℤ) := by simp [position]
  have hm := he (position k i j l) (by rw [hv]; omega)
  rw [Function.comp_apply,rescale_node a b hN]
  simp only [across_position,hv,Int.toNat_natCast,Int.cast_natCast] at hm
  rw [hv,Int.cast_natCast]
  apply hm.trans
  rw [Real.exp_le_exp,Nat.cast_add]
  have ht : 0 ≤ ((2*i:ℕ):ℝ) := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_right (hk.trans (le_add_of_nonneg_right ht)) hη.le]

end

theorem horizontal (β : Band)
    {a p η : ℝ} {N : ℕ} {m n : ℤ} (h : Full β p η) (hη : 0 < η)
    (hN : 0 < N) (hmn : m ≤ n) (hk : 2*a*(N : ℝ) ≤ ((n-m).toNat : ℝ)) (b : ℝ)
    {x y : Whole β} (hx : Word.Prepared β false (0 : Fin 2).succ m x)
    (hy : Word.Prepared β false (0 : Fin 2).succ m y)
    {P Q : Whole β →L[ℂ] Whole β}
    (pP : Tested β true (0 : Fin 2).succ n P) (q : Tested β false (0 : Fin 2).succ m Q) :
    ∃ F : Triple → ℂ, Tube p F ∧ ∀ (i j : ℕ) (l : ℤ), l ≠ 0 → l.natAbs < N →
      ‖F (node a b N i j l) - displacedSample (step β) (carried β P i j) Q x y N l‖ ≤
        Real.exp (-(2*a*η)*(N : ℝ)) := by
  obtain ⟨F, G, hFb, hGb, hF, hG, hFr, hGr, hmove⟩ := moving β hN hx hy pP q
  obtain ⟨x', y', hx', hy', haxial⟩ := axial β hmn hF hG hFb hGb hFr hGr
  obtain ⟨f, hf, he⟩ := extend β h hη hN hk b hx' hy'
  refine ⟨f, hf, fun i j l hl hlN => ?_⟩
  have hread : displacedSample (step β) (carried β P i j) Q x y N l =
      ∫ σ, F σ * translate (-2*l) G (shift (along i j) σ) ∂(XY.freeState β).toMeasure :=
    hmove (along i j) (along_zero i j) l hl hlN
  rw [hread]
  have hreading := integral_congr_ae (μ := (XY.freeState β).toMeasure)
    (.of_forall fun σ => congrArg (F σ * ·) (shifted_reading G i j l σ))
  rw [hreading, haxial (2*i) (tangent j l) (tangent_zero j l)]
  exact he i j l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner
end
