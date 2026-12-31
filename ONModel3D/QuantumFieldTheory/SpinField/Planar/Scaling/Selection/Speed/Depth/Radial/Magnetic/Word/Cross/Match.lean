module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Join

/-! The complete terminal table factors into a fresh center and
the same measured ring. The product of the two factors is kept
until after the two-copy determinant has been taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Band (window measurable_window)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open MeasureTheory Finset Reference
open Meet.Restart.Layer (shift_preserves)
open scoped Classical
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {D L N R₀ : ℕ} (P : Place D L N R₀) (K : Site → Word A R₀ → Law A)
    {q : Letters A}

open Recovery.Layer.Band.Tree (extra extract)
open Meet.Separation (transition origin Outside)
open WordJet (Direction)
variable {B : Type} [Fintype B]

def Place.portion (P : Place D L N R₀) (w : Word (Word A R₀) N) : Exterior.sheet D A :=
  fun i => (Recovery.Layer.Band.Tree.group A N R₀).symm w ⟨i.val-P.z,P.covers i.val i.property⟩

def auxiliary (b : Law A) (L : ℕ) : Law (Word A (L/2)) := Law.array fun _ => b

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem noise_mass (b : Law A) (w : Word (Word A R₀) L) (z : Word A L) :
    (transition (Ring.hide b (L/2) K) w).mass z =
      (auxiliary b L).mass (extract (Nat.div_le_self L 2) z) *
        (Ring.outside K (extra (L/2) w)).mass (extra (L/2) z) := by
  let h := Nat.div_le_self L 2
  have he : transition (Ring.hide b (L/2) K) (extract h w) = auxiliary b L := by
    unfold transition auxiliary
    apply congrArg Law.array
    funext i
    simp [Ring.hide,i.property]
  have ho : Ring.outside (Ring.hide b (L/2) K) (extra (L/2) w) =
      Ring.outside K (extra (L/2) w) := by
    unfold Ring.outside
    apply congrArg Law.array
    funext i
    simp [Ring.hide,(mem_sdiff.mp i.property).2]
  have hs := Ring.split_mass (Ring.hide b (L/2) K) h w (extract h z) (extra (L/2) z)
  rw [Recovery.Layer.Band.Tree.glue_extract h] at hs
  change _ = (transition (Ring.hide b (L/2) K) (extract h w)).mass (extract h z) * _ at hs
  rw [he,ho] at hs
  exact hs

include K in
omit [Nonempty A] in
theorem original_push (hq : Homogeneous q) (hL : L ≤ N) :
    Push (origin (r := R₀) (N := N) q.toMeasure) (entries q (box (4*D))) P.portion := by
  intro f
  rw [← view_push P K hq hL f,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun w _ => ?_
  change _ = ∑ y, origin q.toMeasure w * (transition K (extract hL w)).mass y * f (P.portion w)
  rw [← sum_mul,← mul_sum,Law.total,mul_one]

omit [Nonempty A] in
theorem match_push (hq : Homogeneous q) (hL : L ≤ N) (b : Law A)
    (u : Exterior.sheet D A → Law B) (e : Outside A (L/2) L ≃ B)
    (he : ∀ w z, (Ring.outside K (extra (L/2) (extract hL w))).mass z =
      (u (P.portion w)).mass (e z)) :
    Push (actual (Ring.hide b (L/2) K) q.toMeasure hL)
      (noise (auxiliary b L) (pair (entries q (box (4*D))) u))
      (Prod.map ((Ring.divide A (Nat.div_le_self L 2)).trans
        (Equiv.prodCongr (Equiv.refl _) e)) P.portion) :=
  join_noise (K := fun w => transition (Ring.hide b (L/2) K) (extract hL w))
    (original_push P K hq hL) _ _ fun w z => (noise_mass K b (extract hL w) z).trans
      (congrArg (_ * ·) (he w _))

set_option maxHeartbeats 1200000 in
omit [Nonempty A] in
theorem match_determinant (hq : Homogeneous q) (hL : L ≤ N) (b : Law A)
    (u : Exterior.sheet D A → Law B) (e : Outside A (L/2) L ≃ B)
    (he : ∀ w z, (Ring.outside K (extra (L/2) (extract hL w))).mass z =
      (u (P.portion w)).mass (e z))
    (F : Exterior.sheet D A → Direction) (m : Exterior.sheet D A → ℝ)
    (H : B × Exterior.sheet D A → ℝ) :
    determinant (actual (Ring.hide b (L/2) K) q.toMeasure hL) Prod.fst
      (F ∘ P.view) (m ∘ P.view) (fun x => H (e (extra (L/2) x.1),P.view x)) =
      determinant (pair (entries q (box (4*D))) u) Prod.fst (F ∘ Prod.snd)
        (m ∘ Prod.snd) H := by
  let j := (Ring.divide A (Nat.div_le_self L 2)).trans (Equiv.prodCongr (Equiv.refl _) e)
  have hpush := (match_push P K hq hL b u e he).determinant_eq (b := Prod.fst) (a := Prod.fst)
    j (fun _ => rfl) (F ∘ Prod.snd ∘ forget) (m ∘ Prod.snd ∘ forget)
    (H ∘ forget)
  exact hpush.trans (noise_eq _ (F ∘ Prod.snd) (m ∘ Prod.snd) H (auxiliary b L))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
