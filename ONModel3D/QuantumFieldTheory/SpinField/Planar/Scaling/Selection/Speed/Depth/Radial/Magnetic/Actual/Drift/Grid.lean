module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Size

/-! Transfer the translation estimate to a coarser lattice or
one later layer. The unperturbed averages have no defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono)
open Translate (place)
open Offset
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b k j B H n m d N M r o : ℕ} {P Q : Letters A} {F G : Reverse.Row A N}
    {c δ ε C D T : ℝ} {v : Site}

variable {l : Filter ℕ} {L R S : ℕ → ℕ} {q : ℕ → ℕ → Letters A}
    {V W : ∀ s, ℕ → Reverse.Row A (S s)} {a : ℕ → ℝ}

open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report.Gain.Carrier.Balance (table_crop)

theorem origin (n : ℕ) : (0:Site) ∈ box n := by
  rw [Critical.mem_box_norm,norm_zero]
  exact Nat.cast_nonneg _

theorem center (h : n ≤ N) : τ 0 (box n) ⊆ box N :=
  move_inside (origin 0) (by simpa)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem zero_place (h : n ≤ N) (f : Test A n) : place (center h) f = lift h f := by
  funext x
  exact congrArg f (funext fun i => congrArg x (Subtype.ext (zero_add _)))

theorem mean_place (hp : ∀ S x, 0 < entries P S x) (hh : Homogeneous P)
    (h : τ v (box n) ⊆ box N) (f : Test A n) :
    Update.average hp N (place h f) = Update.average hp n f := by
  rw [Update.average_apply,Update.average_apply]
  exact (table_crop hp hh h).mean f

theorem Stable.average (hp : ∀ s i U x, 0 < entries (q s i) U x)
    (hh : ∀ s i, Homogeneous (q s i)) :
    Stable b l L R q c (S := S) (fun s i => Update.average (hp s i) (S s)) := by
  refine ⟨2,le_rfl,fun B δ _ => .of_forall fun s i _ => ?_⟩
  intro n _ v _ hi h₀ f T hf
  rw [mean_place _ (hh s i),mean_place _ (hh s i),sub_self,abs_zero]
  exact mul_nonneg (Offset.gain_pos ..).le ((normAt_nonneg ..).trans hf)

theorem Stable.shift (h : Stable b l L R q c V) (hl : Tendsto L l atTop) :
    Stable b l L R (Jet.following q) c (fun s i => V s (i+1)) := by
  obtain ⟨k,hk,h⟩ := h
  refine ⟨k,hk,fun B δ hδ => ?_⟩
  filter_upwards [h (B+1) δ hδ,hl.eventually_ge_atTop 1] with s hs ht i hi
  exact (hs _ (hi.next ht)).mono le_rfl (room_mono (Nat.le_succ _) _)
    (spread_mono (Nat.le_succ _) _) le_rfl

theorem Stable.grid (h : Stable 1 l L R q c V) (hl : Tendsto L l atTop) (m : ℕ) :
    Stable (width m) l L R q c V := by
  obtain ⟨k,hk,h⟩ := h
  refine ⟨k,hk,fun B δ hδ => ?_⟩
  filter_upwards [h (B+1) δ hδ,hl.eventually_ge_atTop (width m+m)] with s hs ht i hi
  intro n hn v hv h' h₀ f T hf
  have hw : combine (spread B (L s)) m ≤ spread (B+1) (L s) := by
    unfold spread combine
    rw [add_mul,one_mul,pow_add]
    have he := ht.trans (Nat.lt_two_pow_self (n := L s)).le
    refine le_trans ?_ (Nat.mul_le_mul_left (2^(B*L s)) he)
    rw [mul_add]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by positivity)) _
  exact (hs i (hi.mono (Nat.le_succ _))).one
    (hn.trans (room_mono (Nat.le_succ _) _)) (box_subset hw (Translate.center m hv)) h' h₀ hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
