module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Sensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a common starting depth for every thick reading around a
true leg or a short template leg. -/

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
    {i : Chain (Contact.form t)} {k B N : ℕ} {T : ℝ}

open Network.Flow.Mark (Book)
variable {a : Signal.Mark} {g : ℕ} {ρ : Spacing} {b : Book κ}
    {u : Cut.Atom (Contact.form t)}

def Fits (m N j d : ℕ) :=
  Room m (j^N) d ∧ 2 * Nat.sqrt (Contact.sizeBox m * width m^j) ≤ width (cell m (j^N) d) ∧
    d ≤ width m * width m^j

theorem shrink (h : 32 ≤ ρ.val * g)
    (ha : 2 * Nat.sqrt (Contact.sizeBox m * width m^j) *
      (width m * (g*thickness 4 (j^N))) ≤ a.2.1) :
    2 * Nat.sqrt (Contact.sizeBox m * width m^j) * (width m * (32*thickness 4 (j^N))) ≤
      diameter ρ a := by
  apply Nat.le_floor
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) ρ.property.le)
  push_cast
  have hp : 0 ≤ (2:ℝ)*Nat.sqrt (Contact.sizeBox m * width m^j)*width m*thickness 4 (j^N) :=
    by positivity
  linarith only [mul_le_mul_of_nonneg_left h hp]

theorem aperture (N : ℕ) (hm : F.period = (width m : ℝ)) (hρ : ρ.val ≤ 1)
    (hb : b.unit.val ≤ 1) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t),
      ∀ u : Cut.Atom (Contact.form t), Allowed u →
      Fits m N j (diameter ρ (point b t j u)) ∧
      (point b t j u).2.1 ≤ width m * width m^j := by
  obtain ⟨D,hD,hd⟩ := Short.sizes b.unit hb F
  have hbase := F.period_gt.trans_eq hm
  obtain ⟨g,hg⟩ := exists_nat_ge (32 / ρ.val)
  rw [div_le_iff₀ ρ.property,mul_comm] at hg
  obtain ⟨C,hC,hc⟩ := Contact.enlarge (F := F)
    (third_room N hbase (Contact.sizeBox m) g) hD
  refine ⟨C,hD.trans hC,fun t j hj u hu => ?_⟩
  obtain ⟨h₁,h₂⟩ := hd t j ((Layer.later (F.size_nonneg t) hC).trans hj) _ hu
  conv_lhs at h₁ => rw [hm]
  conv_rhs at h₂ => rw [hm]
  have he : (point b t j u).2.1 = ⌊(width m:ℝ)^j * Short.size b.unit F.ratio.val (scene t) u⌋₊ := by
    rw [point_size _ _ hu,Signal.step]
    simp only [hm,div_inv_eq_mul,mul_comm]
  have hi : (point b t j u).2.1 ≤ width m * width m^j := by
    rw [he]
    refine Nat.floor_le_of_le ?_
    rw [Nat.cast_mul,Nat.cast_pow,mul_comm (width m:ℝ)]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hm' := shrink (a := point b t j u) (m := m) (j := j) (N := N) hg
    (by rw [he]; exact hc t j hj _ h₁)
  obtain ⟨h₃,h₄⟩ := third_fit hbase
    (show 0 < Contact.sizeBox m by unfold Contact.sizeBox; positivity) (by decide : 0 < 32) hm'
  refine ⟨⟨⟨by exact_mod_cast hbase,h₃⟩,?_,?_⟩,hi⟩
  · rw [cell,width_extent]
    exact h₄
  exact le_trans (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
