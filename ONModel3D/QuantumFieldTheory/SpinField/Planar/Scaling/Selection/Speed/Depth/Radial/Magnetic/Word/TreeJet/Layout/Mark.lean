module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Radix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one translated center for every mark on a chain, with the
radius rounded separately at each marked level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Network
open Network.Diagram (Shape Data Chain Branch Node)
open Magnetic.Word.Geometry (scene loc unit scale Allowed)
open QFTInfra.Foundation (Point radius)
open Stress (position)
open Filter
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {R : Spacing}
    {i : Chain (Contact.form t)} {k B : ℕ} {T : ℝ}

def pin (t : F.Tone) (j : ℕ) (i : Chain (Contact.form t)) :=
  Collision.cell (Signal.step F j) (((scene t).2 i).1 - Signal.shift F.ratio.val (scene t))

def span (R : Spacing) (t : F.Tone) (j : ℕ) (i : Chain (Contact.form t)) (k : ℕ) :=
  ⌊R.val * scale F.ratio.val (scene t) i k / (Signal.step F j).val⌋₊

def wall (m N : ℕ) (R : Spacing) (t : F.Tone) (j : ℕ) (i : Chain (Contact.form t)) (k : ℕ) :=
  report m (j^N) (span R t j i k) (pin t j i)

def physical (T : ℝ) (B : ℕ) (t : F.Tone) (i : Chain (Contact.form t)) :=
  Tree.anchor T (scene t) (.inr i) - Target.origin T B (scene t)

theorem pin_mark (t : F.Tone) (j : ℕ) (i : Chain (Contact.form t)) :
    pin t j i = Collision.cell (Signal.step F j)
      (Signal.place F.ratio.val (scene t) (.inr (i,0,0,0))) := by
  rw [Signal.place,loc,smul_zero,add_zero]
  rfl

theorem zero_allowed (hk : k < (Contact.form t).2.2 i + 1) :
    Allowed (.inr (i,k,0,0) : Cut.Atom (Contact.form t)) :=
  ⟨hk,by simp [radius]⟩

theorem span_le (R : Spacing) (t : F.Tone) (j : ℕ) (i : Chain (Contact.form t)) (k : ℕ) :
    (Signal.step F j).val * span R t j i k ≤ R.val * scale F.ratio.val (scene t) i k := by
  rw [mul_comm,← le_div_iff₀ (Signal.step F j).property]
  exact Nat.floor_le (div_nonneg (mul_nonneg R.property.le
    (Magnetic.Word.Geometry.scale_pos F.ratio.property _ _ _).le) (Signal.step F j).property.le)

theorem le_span (R : Spacing) (t : F.Tone) (j : ℕ) (i : Chain (Contact.form t)) (k : ℕ) :
    R.val * scale F.ratio.val (scene t) i k <
      (Signal.step F j).val * (span R t j i k + 1 : ℝ) := by
  rw [mul_comm (Signal.step F j).val,← div_lt_iff₀ (Signal.step F j).property]
  exact Nat.lt_floor_add_one _

theorem spans (N : ℕ) (hm : F.period = (width m : ℝ)) (hR : R.val ≤ 1) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t),
      ∀ i : Chain (Contact.form t), ∀ k < (Contact.form t).2.2 i + 1,
      Room m (j^N) (span R t j i k) ∧
      2 * Nat.sqrt (Contact.sizeBox m * width m^j) ≤ width (cell m (j^N) (span R t j i k)) ∧
      span R t j i k ≤ width m * width m^j := by
  obtain ⟨D,hD,hd⟩ := Short.sizes R hR F
  have hb := F.period_gt.trans_eq hm
  obtain ⟨C,hC,hc⟩ := Contact.enlarge (F := F)
    (third_room N hb (Contact.sizeBox m) 32) hD
  refine ⟨C,hD.trans hC,fun t j hj i k hk => ?_⟩
  obtain ⟨h₁,h₂⟩ := hd t j ((Layer.later (F.size_nonneg t) hC).trans hj) _ (zero_allowed hk)
  conv_lhs at h₁ => rw [hm]
  conv_rhs at h₂ => rw [hm]
  obtain ⟨h₃,h₄⟩ := third_fit hb
    (show 0 < Contact.sizeBox m by unfold Contact.sizeBox; positivity) (by decide : 0 < 32)
    (hc t j hj _ h₁)
  let z := Short.size R F.ratio.val (scene t) (.inr (i,k,0,0))
  have he : span R t j i k = ⌊(width m:ℝ)^j * z⌋₊ := by
    change ⌊R.val * scale F.ratio.val (scene t) i k / (F.period^j)⁻¹⌋₊ =
      ⌊(width m:ℝ)^j * (scale F.ratio.val (scene t) i k * R.val)⌋₊
    rw [show F.period^j = (width m:ℝ)^j by rw [hm],div_inv_eq_mul,mul_comm _ ((width m:ℝ)^j),mul_comm R.val]
  rw [he,cell,width_extent]
  refine ⟨⟨by exact_mod_cast hb,h₃⟩,h₄,?_⟩
  refine Nat.floor_le_of_le ?_
  rw [Nat.cast_mul,Nat.cast_pow,mul_comm (width m:ℝ)]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
