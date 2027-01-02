module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Parcel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single pair of apertures suffices for all ready words. Reserve four cell widths beyond the margin for an unperturbed letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Critical Reference TreeJet Network Network.Diagram Filter Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Allowed scene)
open Contact (marks Words)
open Relay.Positive (inner)
open Survey (Index)
open QFTInfra.Foundation (radius)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {m j n₀ : ℕ}
    {R ρ : Spacing} {t : F.Tone} {w : Words t} {ε : ℝ}

local notation "W" => marks b t j w

theorem location (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hw : Ready ε t j w) (i : Index W) :
    ‖((W).get i).1‖ ≤ ((1+8*width m*width m^j:ℕ):ℝ) := by
  let u := Target.atom w i
  have hu : Allowed u := hw.safe.allowed _ (Target.atom_mem i)
  have hs : radius (Signal.place F.ratio.val (scene t) u) ≤ 8*F.period := by
    have he : ∃ v : Cut.Atom (Contact.form t), Allowed v := ⟨u,hu⟩
    rw [Signal.place,Signal.shift,dite_eq_left he]
    exact Exchange.Annulus.span hA _ _ hu he.choose_spec
  rw [Layout.located hw,Layout.point,Short.mark_eq _ _ _ _ hu]
  have hh := Signal.bound (Signal.step F j) (b := 8*F.period/9) (hs.trans_eq (by ring))
  refine (mem_box_norm.mp hh).trans (Nat.cast_le.mpr (Nat.ceil_le.mpr ?_))
  change ((F.period^j)⁻¹+9*(8*F.period/9))/(F.period^j)⁻¹ ≤ _
  rw [hm,add_div,div_self (by have := width_pos m; positivity),div_inv_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem margin (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hb : b.unit.val ≤ 1) (hρ : (width m:ℝ)*ρ.val ≤ 1) (he : 2*ρ.val ≤ ε)
    (hj : 25*width m+1 ≤ j) (hn : n₀ ≤ j)
    (h : Layout.Schedule m 1 R ρ b t j) (h' : Layout.Schedule m 1 R (inner ρ) b t j)
    (hw : Ready ε t j w) :
    Margin m j n₀ ρ (fun i : Index W => (W).get i) := by
  have hmax (i : Index W) : ((W).get i).2.1 ≤ width m*width m^j := by
    rw [Layout.located hw]
    exact h.original _ (hw.safe.allowed _ (Target.atom_mem i))
  refine ⟨hj,hn,hρ,h'.indexed hw,h.indexed hw,hmax,fun i => ?_,fun _ _ => h.separate hw he hb⟩
  have hd := Nat.one_lt_cast (α := ℝ) |>.mp (F.period_gt.trans_eq hm)
  have ha : 1 + 6*width m ≤ width m^j := by
    refine (show 1+6*width m ≤ 8*width m by omega).trans ?_
    refine le_trans ?_ (Nat.pow_le_pow_right (width_pos m) (by omega : 4 ≤ j))
    rw [pow_succ _ 3]
    exact Nat.mul_le_mul_right _ ((by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_left hd 3))
  refine (add_le_add (add_le_add (location hm hA hw i) (Nat.cast_le.mpr (hmax i))) le_rfl).trans ?_
  exact_mod_cast (by unfold Layout.smallBox; rw [add_mul,one_mul]; linarith only [ha] :
    1+8*width m*width m^j+width m*width m^j+6*width m ≤ Layout.smallBox m j)

theorem margins (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hb : b.unit.val ≤ 1) (hρ : (width m:ℝ)*ρ.val ≤ 1) (he : 2*ρ.val ≤ ε)
    (n₀ : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t),
      ∀ w, Ready ε t j w →
        Margin m j n₀ ρ (fun i : Index (marks b t j w) => (marks b t j w).get i) := by
  have h₀ : ρ.val ≤ 1 := (le_mul_of_one_le_left ρ.property.le
    (Nat.one_le_cast.mpr (width_pos m))).trans hρ
  have h₁ : (inner ρ).val ≤ 1 := by
    linarith only [Relay.Positive.inner_le ρ,h₀]
  obtain ⟨C,hC,h₁'⟩ := Layout.schedule (N := 1) le_rfl hm h₀ h₀ hb
  obtain ⟨D,_,h₂'⟩ := Layout.schedule (N := 1) le_rfl hm h₀ h₁ hb
  obtain ⟨E,hE,h₃⟩ := Contact.enlarge (F := F) (eventually_ge_atTop (max (25*width m+1) n₀))
    (hC.trans (le_max_left C D))
  refine ⟨E,(hC.trans (le_max_left C D)).trans hE,?_⟩
  intro t j hj w hw
  obtain ⟨hl,hn⟩ := max_le_iff.mp (h₃ t j hj)
  exact margin hm hA hb hρ he hl hn
    (h₁' t j ((Layer.later (F.size_nonneg t) ((le_max_left ..).trans hE)).trans hj))
    (h₂' t j ((Layer.later (F.size_nonneg t) ((le_max_right ..).trans hE)).trans hj)) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
