module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use a common price for every real and formal template, independent of the degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

namespace Entry

open Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Layout (Placed Schedule budget core cover pin span sensor point diameter)
open Network
open Network.Diagram (Branch Chain)
open Magnetic.Word.Geometry (scene Allowed)
open Network.Flow.Mark (Book)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m j : ℕ} {K : Channel (width m) A}
    {N B d k : ℕ} {p : Site} {R ρ : Spacing} {κ : Type} {F : Flow.Frame κ}
    {book : Book κ} {t : F.Tone} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)} {r δ η ε : ℝ}
local notation "W" => box (Survey.extentBox m j)
variable {M : Model (↥(box (Survey.extentBox m j)) → A)}
open QFTInfra.Foundation (Point radius)
open Stress.Insertion.Radial (Word)
open Cut (Atom)
variable {s k₀ d₀ l : ℕ} {a ξ D H : ℝ}

local notation "F₀" => Jets A m N ρ book t j
local notation "G₀" => Replace.Report A m N ρ book t j
variable (h : Context K N R ρ book t j ε) (hk : k < (Contact.form t).2.2 i+1)
    (f : Jets A m N ρ book t j) (g : Replace.Report A m N ρ book t j)

structure Narrow (D δ : ℝ) (s : ℕ) (r : ℝ) : Prop where
  cap : 1 ≤ D
  price : ∀ u : Cut.Atom (Contact.form t), Allowed u → ∀ o, testNorm s r (f u o) ≤ 6*D
  scalar : ∀ u : Cut.Atom (Contact.form t), Allowed u → ∀ o, |g u o| ≤ D
  small : ∀ u : Cut.Atom (Contact.form t), Allowed u → ∀ o, testNorm s r (f u o - C (g u o)) ≤ δ*(8*D+1)

def limit (D : ℝ) (l : ℕ) := (2*(6*D))^l

theorem limit_one (hD : 1 ≤ D) : 1 ≤ limit D l :=
  one_le_pow₀ (by linarith)

variable {f g}

omit [Fintype A] in
theorem Narrow.word (hc : Narrow f g D δ s r) (hd : 0 ≤ δ)
    (w : Word) (y : Fin w.length → Point 2)
    (ha : ∀ a, Allowed (atom t i k w y a)) (hw : w.length ≤ l)
    (z : ∀ a, Output A (template m N ρ book t j i k w y a)) :
    let v := ∏ a, g (atom t i k w y a) (z a)
    let X := reportWord (i := i) (k := k) f w y z
    |v| ≤ limit D l ∧ testNorm s r X ≤ limit D l ∧
      testNorm s r (X-C v) ≤ δ*(8*D+1)*limit D l := by
  have hD := hc.cap
  have hb : 1 ≤ 6*D := by linarith
  have hn : testNorm s r 1 ≤ 1 := by
    rw [test_one]
  let p := fun a => f (atom t i k w y a) (z a)
  let q := fun a => C (g (atom t i k w y a) (z a))
  have hp (a) : testNorm s r (p a) ≤ 6*D := hc.price _ (ha a) _
  have hq (a) : testNorm s r (q a) ≤ 6*D := by
    unfold q
    rw [testNorm,radius_C,realNorm_eq]
    exact (hc.scalar _ (ha a) _).trans (by linarith)
  have hh (X : Fin w.length → Direction) (hX : ∀ a, testNorm s r (X a) ≤ 6*D) :
      testNorm s r (∏ a, X a) ≤ limit D l := by
    refine (WordJet.prod_le hn univ X (B := fun _ => 2*(6*D)) fun a _ =>
      (hX a).trans (by linarith)).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ (by linarith) hw
  dsimp only
  refine ⟨?_,hh p hp,?_⟩
  · have hq' := hh q hq
    unfold q at hq'
    rwa [← map_prod,testNorm,radius_C,realNorm_eq] at hq'
  · rw [map_prod]
    have he : 0 ≤ δ*(8*D+1) := by positivity
    refine (Cut.change (p := p) (q := q) (w := fun _ => 6*D) hn he
      (fun a _ => ⟨hp a,hq a,(hc.small _ (ha a) _).trans (le_mul_of_one_le_right he hb)⟩)).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hw) he



theorem Narrow.left (hc : Narrow f g D δ s r) (hd : 0 ≤ δ)
    (hb : (book.scheme (Contact.form t)).Bounded l H) (v : κ) :
    (left h hk f g v).Bound s r (δ*(8*D+1)*limit D l) (limit D l) H := by
  obtain ⟨hlen,hwt⟩ := Replace.length_front hb hk v
  have aux (w : (book.inner v).support) :=
    hc.word (i := i) (k := k) hd w.val.val w.val.val.point
      (fun a => ⟨hk,(w.val.property a).2.le.trans (book.small.trans (by norm_num))⟩) (hlen w)
  exact ⟨hwt,limit_one hc.cap,fun w y => (aux w y).1,fun w y => (aux w y).2.1,
    fun w y => (aux w y).2.2⟩

theorem Narrow.right (hc : Narrow f g D δ s r) (hd : 0 ≤ δ)
    (hb : (book.scheme (Contact.form t)).Bounded l H) (v : κ) :
    (right h hk f g v).Bound s r (δ*(8*D+1)*limit D l) (limit D l) H := by
  obtain ⟨hlen,hwt⟩ := Replace.length_rear hb hk v
  have aux (w : (book.outer v).support) :=
    hc.word (i := i) (k := k) hd w.val.val w.val.val.outer
      (fun a => ⟨hk,(Flow.Pattern.inverted_high w.val a).2.le⟩) (hlen w)
  exact ⟨hwt,limit_one hc.cap,fun w y => (aux w y).1,fun w y => (aux w y).2.1,
    fun w y => (aux w y).2.2⟩

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
