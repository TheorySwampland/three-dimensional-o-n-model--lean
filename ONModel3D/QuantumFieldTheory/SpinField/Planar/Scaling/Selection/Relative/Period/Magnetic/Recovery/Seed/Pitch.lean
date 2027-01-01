module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Frond

/-! Relate the geometric lattice spacing to the child layout and its nested integer offsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

def pitch (m d : ℕ) := ((width m:ℝ)^d)⁻¹

theorem pitch_pos (m d : ℕ) : 0 < pitch m d := by
  have h : 0 < (width m:ℝ) := by exact_mod_cast width_pos m
  exact inv_pos.mpr (pow_pos h d)

theorem pitch_small (m d : ℕ) : pitch m d ≤ 1 := by
  have h : (1:ℝ) ≤ width m := by exact_mod_cast Nat.succ_le_of_lt (width_pos m)
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h)

theorem pitch_period (d : ℕ) (hp : ∃ p : ℤ, (width m:ℝ) = F.period^p) :
    ∃ p : ℤ, pitch m d = F.period^p := by
  obtain ⟨p,hp⟩ := hp
  exact ⟨-(p*d),by rw [pitch,hp,zpow_neg,zpow_mul,zpow_natCast]⟩

theorem pitch_add (m d t : ℕ) : pitch m (d+t) = pitch m t * pitch m d := by
  rw [pitch,pitch,pitch,pow_add,mul_inv_rev]

theorem pitch_offset (m d t : ℕ) (i : Site) :
    pitch m (d+t) • embed (offset m d i) = pitch m t • embed i := by
  have h : 0 < (width m:ℝ) := by exact_mod_cast width_pos m
  rw [offset,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow,
    smul_smul,pitch_add,mul_assoc,show pitch m d = ((width m:ℝ)^d)⁻¹ from rfl,
    inv_mul_cancel₀ (pow_pos h d).ne',mul_one]

structure Cells (m t : ℕ) (x : Fin k → Site) (L : Layout F v u k) : Prop where
  center : ∀ i, L.center i = pitch m t • embed (x i)
  scale : ∀ i, (L.scale i).val = pitch m t

variable {A : Layout F v u k} {x : Fin k → Site} {Y : Fin k → Finset Site}
    {B : ∀ i, Layout F q v (Y i).card}

theorem Cells.nested (h : Cells m t x A)
    (hb : ∀ i, OnGrid (Y i) (B i) (pitch m d)) :
    Frames (Y := Y) A B (offset m d ∘ x) (fun _ => pitch m d) (pitch m (d+t)) :=
  ⟨fun i => (h.center i).trans (pitch_offset m d t (x i)).symm,
    fun i => by rw [h.scale,pitch_add],hb⟩

theorem contained_join {y : Fin k → Site} {e : ℝ} {c₀ : Fin k → ℝ}
    (hc : ∀ i, A.center i = e • embed (y i))
    (hs : ∀ i, (A.scale i).val * c₀ i = e)
    (hb : ∀ i, Contained q v (c₀ i) (Y i))
    (he : UnionOf y Y X) : Contained q u e X := by
  intro z hz
  obtain ⟨i,w,hw,rfl⟩ := (he z).mp hz
  have hi := mul_le_mul_of_nonneg_left (hb i w hw) (A.scale i).property.le
  rw [mul_add,← mul_assoc,hs,← norm_smul_of_nonneg (A.scale i).property.le,smul_smul,hs] at hi
  rw [map_add,smul_add,← hc]
  exact (add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_assoc _ _ _).le.trans ((add_le_add le_rfl hi).trans (A.inside i)))

theorem Cells.contained (h : Cells m t x A)
    (hb : ∀ i, Contained q v (pitch m d) (Y i))
    (he : UnionOf (offset m d ∘ x) Y X) :
    Contained q u (pitch m (d+t)) X :=
  contained_join (A := A) (c₀ := fun _ => pitch m d)
    (fun i => (h.center i).trans (pitch_offset m d t (x i)).symm)
    (fun i => by rw [h.scale,pitch_add]) hb he


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
