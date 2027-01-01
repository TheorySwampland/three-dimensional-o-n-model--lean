module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Attach
import Mathlib.Tactic.Positivity

/-! The initial observation reads letters directly. It can be appended
to the first annular experiment as a private bottom record, even
though no channel step is applied to the revealed letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference TreeJet Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Meet.Reading (project)
open TreeJet.Layout (budget)
open scoped Classical

variable {A : Type} [Fintype A] {m N j d B k L n : ℕ} {p : Site}
    {K : Channel (width m) A} {U V : Finset Site}

def read (A : Type) [Fintype A] (h : U ⊆ V) : Kernel (↥V → A) (↥U → A) :=
  Kernel.reveal (project h)

theorem read_uses (A : Type) [Fintype A] (h : U ⊆ V) : (read A h).Uses ↑U := by
  intro y z he
  have hz : project h y = project h z := funext fun i => he _ i.property
  exact congrArg (Kernel.reveal id).prob hz

variable (h : Placed m N j d p) (hc : Meet.Mixing.Interior K)
    (ht : U ⊆ TreeJet.Layout.inner m (j^N) d p)

include h ht in
theorem Placed.fits : U ⊆ domain m j := ht.trans (nested.trans h.window)

theorem Placed.read_housed (P : Recovery.Letter.Sensor A 0 L) (hr : 3*(width L*d) ≤ 4*n) :
    (read A (h.fits ht)).Housed P (center 0 L p) n := by
  have hu := (read_uses A (h.fits ht)).mono (coe_subset.mpr (ht.trans nested))
  intro f σ τ he
  apply hu.inside P f
  intro x hx
  apply he
  rw [mem_coe,mem_box_norm,← sub_eq_neg_add]
  exact (le_add_of_nonneg_right zero_le_one).trans (h.room.raw
    ⟨by rw [dist_self]; positivity,hr⟩ hx)

variable [Nonempty A] {Q : Model (↥(domain m j) → A)} {r δ η : ℝ}

set_option maxHeartbeats 1000000 in
theorem Placed.reveal (hB : budget m N ≤ B) (hq : Transferable K B j k r δ η Q)
    (hb : U.card ≤ j*Entry.cost N j) :
    Passage Q k r δ η ↑(TreeJet.Layout.outer m (j^N) d p) (h.sample hc) (read A (h.fits ht)) := by
  have hm := (read_uses A (h.fits ht)).mono (coe_subset.mpr ht)
  refine ⟨(h.sensor hc).uses,hm.mono (coe_subset.mpr nested),
    fun o => sum_pos (fun x _ => mul_pos (Q.positive x) (UniqueCFT.Report.Law.positive _ o))
      univ_nonempty,fun W hw => ?_⟩
  obtain ⟨a⟩ : Nonempty A := inferInstance
  let E := Kernel.reveal (restrictTo a W : (↥(domain m j) → A) → _)
  refine ⟨a,hq ?_⟩
  have h₀ : j ≤ B*j := Nat.le_mul_of_pos_left _ (by unfold budget at hB; omega)
  obtain ⟨hr,hu⟩ := h.parameters hB
  have g := (h.sensor hc).bundle.sensed
  refine ⟨domain_bound hB,h.degree.1,h.length.trans h₀,hr,hu,
    ⟨(read A (h.fits ht)).privateLaw,E.privateLaw,?_,?_⟩,
    ⟨j,h₀,g.widen (Entry.cost_le hB h.large)⟩,⟨j,h₀,?_⟩⟩
  · intro x y e
    exact hm x y fun i hi => e i (mem_box_norm.mpr ((Block.mem_move_box _ _ _).mp hi))
  · intro x y e
    exact reveal_outside a hw x y fun i hi => e i fun hh =>
      hi ((Block.mem_move_box _ _ _).mpr (mem_box_norm.mp hh))
  exact g.attach (h.fits ht) (Kernel.reveal (id : (↥U → A) → _)).privateLaw
    ((Nat.add_le_add (Nat.le_mul_of_pos_left _ h.positive) hb).trans (Entry.paired hB h.large))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
